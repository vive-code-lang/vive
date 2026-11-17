#include <stdio.h>
#include <string.h>
#include "jpeg2000.h"
#include "libavutil/intfloat.h"
#include "libavutil/log.h"
static AVCodec encoder;
int av_codec_is_encoder(const AVCodec *p) { return p == &encoder; }
static void emit(unsigned k) { fwrite(&k, sizeof k, 1, stdout); }
int main(void) {
    av_log_set_level(AV_LOG_QUIET);
    ff_jpeg2000_init_tier1_luts();
    for (int f=0; f<65536; f++) {
        int x;
        emit(ff_jpeg2000_getsgnctxno(f,&x)); emit(x); emit(ff_jpeg2000_getrefctxno(f));
        for (int b=0;b<4;b++) emit(ff_jpeg2000_getsigctxno(f,b));
    }
    for(int st=0;st<64;st++) for(int p=0;p<100;p++) emit(needs_termination(st,p));
    for(int n=-63;n<=63;n++) for(int d=1;d<32;d++) { emit(ff_jpeg2000_ceildiv(n,d)); emit(ff_jpeg2000_ceildivpow2(n,d)); }
    Jpeg2000T1Context t={.stride=17};
    for(int y=0;y<11;y++) for(int x=0;x<14;x++) ff_jpeg2000_set_significance(&t,x,y,(x+y)%3);
    fwrite(t.flags,sizeof t.flags,1,stdout);
    for(int transform=0;transform<3;transform++) for(int style=0;style<3;style++) for(int origin=0;origin<2;origin++)
    for(int enc=0;enc<2;enc++){
        AVCodecContext av={.max_pixels=1LL<<30,.codec=enc?&encoder:NULL};
        Jpeg2000Component c={.coord={{origin,74},{origin,52}},.coord_o={{origin,74},{origin,52}}};
        Jpeg2000CodingStyle s={.nreslevels=4,.nreslevels2decode=4,.log2_cblk_width=2,.log2_cblk_height=3,.nlayers=2,.transform=transform};
        Jpeg2000QuantStyle q={.quantsty=style};
        for(int i=0;i<4;i++){s.log2_prec_widths[i]=4;s.log2_prec_heights[i]=5;}
        for(int i=0;i<12;i++){q.expn[i]=7+i;q.mant[i]=i*65;}
        int ret=ff_jpeg2000_init_component(&c,&s,&q,10,1,1,&av);
        emit(ret); if(ret) return 2;
        for(int j=0;j<4;j++){
            Jpeg2000ResLevel *r=c.reslevel+j;
            fwrite(r->coord,sizeof r->coord,1,stdout);emit(r->nbands);emit(r->num_precincts_x);emit(r->num_precincts_y);
            for(int k=0;k<r->nbands;k++){
                Jpeg2000Band *b=r->band+k;
                fwrite(b->coord,sizeof b->coord,1,stdout);emit(b->i_stepsize);emit(av_float2int(b->f_stepsize));
                for(int v=0;v<r->num_precincts_x*r->num_precincts_y;v++) {
                    Jpeg2000Prec *p=b->prec+v;
                    fwrite(p->coord,sizeof p->coord,1,stdout);emit(p->nb_codeblocks_width);emit(p->nb_codeblocks_height);
                    for(int z=0;z<p->nb_codeblocks_width*p->nb_codeblocks_height;z++){
                        Jpeg2000Cblk *bl=p->cblk+z;
                        fwrite(bl->coord,sizeof bl->coord,1,stdout);emit(bl->lblock);emit(!!bl->layers);
                        Jpeg2000TgtNode *n=p->cblkincl+z;
                        while(n){emit(n-p->cblkincl);n=n->parent;}
                    }
                }
            }
        }
        ff_jpeg2000_reinit(&c,&s);
        ff_jpeg2000_cleanup(&c,&s);
        if(c.reslevel || c.i_data || c.f_data) return 3;
    }
    return ferror(stdout);
}
