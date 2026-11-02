// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
struct VP8Context;
static void hook_edge(struct VP8Context *s);
#define VP8_EXTRA_HOOK(s) hook_edge(s)
#define main edge_capture_main
#include "callback_capture.c"
#undef main
static VideoDSPContext saved;
static struct Tile {uint8_t header[8],source[441],expected[441];} tiles[3][16];
static unsigned observed[3],tile_rng=19417;
static int clamp_coord(int x,int size){return x<0?0:x>=size?size-1:x;}
static void observed_edge(uint8_t *out,const uint8_t *src,ptrdiff_t ds,ptrdiff_t ss,int bw,int bh,int x,int y,int w,int h){
    int family=bw==9?0:bw==13?1:bw==21?2:-1;struct Tile *sample=NULL;
    if(family>=0&&bw==bh){
        unsigned n=++observed[family];tile_rng=tile_rng*1664525u+1013904223u;
        unsigned j=n<=16?n-1:tile_rng%n;
        if(j<16){
            sample=&tiles[family][j];memset(sample,0xa5,sizeof *sample);
            int x0=clamp_coord(x,w),x1=clamp_coord(x+bw-1,w),y0=clamp_coord(y,h),y1=clamp_coord(y+bh-1,h);
            const uint8_t *base=src-(ptrdiff_t)y*ss-x;sample->header[0]=bw;sample->header[1]=x1-x0+1;sample->header[2]=y1-y0+1;sample->header[3]=clip_id;
            AV_WL16(sample->header+4,x-x0);AV_WL16(sample->header+6,y-y0);
            for(int a=y0;a<=y1;++a)memcpy(sample->source+(a-y0)*(x1-x0+1),base+a*ss+x0,x1-x0+1);
        }
    }
    saved.emulated_edge_mc(out,src,ds,ss,bw,bh,x,y,w,h);
    if(sample)for(int row=0;row<bh;++row)memcpy(sample->expected+row*21,out+row*ds,bw);
}
static void hook_edge(struct VP8Context *s){saved=s->vdsp;s->vdsp.emulated_edge_mc=observed_edge;}
int main(int argc,char **argv){
    if(argc!=4)return 2;FILE *f=fopen(argv[3],"wb"),*unused=tmpfile();if(!f||!unused)return 3;
    for(clip_id=0;clip_id<2;++clip_id){int err=decode(argv[1+clip_id],unused);if(err)return err;}
    for(int k=0;k<3;++k){unsigned count=observed[k];fprintf(stderr,"%d tile calls %u\n",(int[]){9,13,21}[k],count);
        fwrite(tiles[k],sizeof(struct Tile),count<16?count:16,f);}
    int a=fclose(f),b=fclose(unused);return a||b;
}
