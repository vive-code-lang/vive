/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Appended after FFmpeg dec.c so both native and checked static entry points are observable. */
#include <stdio.h>
#include <limits.h>
static VVCFrameContext frame;
static SliceContext sc;
static H266RawSliceHeader sh;
static H266RawSlice raw;
static VVCFrame ref;
static RefPicList lists[2];
static CodedBitstreamUnit unit;
static H2645NAL nal;
static uint8_t data[64+AV_INPUT_BUFFER_PADDING_SIZE];
static int fail_alloc=-1,calls;
static int reject(void){return calls++==fail_alloc;}
void *probe_realloc(void *base,size_t count,size_t size){return reject()?NULL:av_realloc_array(base,count,size);}
void *probe_mallocz(size_t size){return reject()?NULL:av_mallocz(size);}
void *probe_calloc(size_t count,size_t size){return reject()?NULL:av_calloc(count,size);}

static void release(AVRefStructOpaque tag,void *obj){printf("release %u\n",*(unsigned *)obj);}
static void *owned(unsigned n)
{
    unsigned *p=av_refstruct_alloc_ext(sizeof(*p),0,NULL,release);*p=n;return p;
}
static void storage(void)
{
    for (int at=0;at<12;at++) {
        frame.slices=NULL;frame.nb_slices=frame.nb_slices_allocated=0;
        calls=0;fail_alloc=at;
        for(int i=0;i<8;i++) {
            int r=slices_realloc(&frame);
            printf("reserve %d/%d -> %d %d/%d %d\n",at,i,r,frame.nb_slices,frame.nb_slices_allocated,frame.slices!=NULL);
            if (r<0) break;
            SliceContext *s=frame.slices[frame.nb_slices++];
            printf("slot %d\n",s->slice_idx);
            s->ref=owned(2*i);s->sh.r=owned(2*i+1);
            s->eps=av_calloc(2,sizeof(*s->eps));s->nb_eps=2;
        }
        fail_alloc=-1;calls=0;
        /* Partial allocation must be retryable, including when the pointer table grew. */
        int r=slices_realloc(&frame);
        printf("retry %d %d %d/%d\n",at,r,frame.nb_slices,frame.nb_slices_allocated);
        slices_free(&frame);
        printf("cleared %d/%d %d\n",frame.nb_slices,frame.nb_slices_allocated,frame.slices!=NULL);
        slices_free(&frame);
    }
}
static void references(int large)
{
    frame.ref=&ref;sc.rpl=lists;
    for(unsigned k=0;k<(large?24:80);k++) {
        const int extremes[]={INT_MIN,INT_MAX,-17,17,0,INT_MIN+9,INT_MAX-9};
        ref.poc=large?extremes[k%7]:(int)k-39;
        sh.sh_slice_type=k%7==0?VVC_SLICE_TYPE_P:VVC_SLICE_TYPE_B;
        for(unsigned list=0;list<2;list++) {
            unsigned count=(k+2*list)%8;sh.num_ref_idx_active[list]=count;
            for(unsigned i=0;i<count;i++) {
                VVCRefPic *r=&sc.rpl[list].refs[i];
                r->poc=large?extremes[(k+3*i+list)%7]:ref.poc+(int)((i+k+list)%6)-2;
                r->is_lt=(i+k)%5==0;
            }
        }
        sc.sh.ref_idx_sym[0]=9;sc.sh.ref_idx_sym[1]=-5;
        smvd_ref_idx(&frame,&sc);
        printf("refs %u %d %d %d\n",k,ref.poc,sc.sh.ref_idx_sym[0],sc.sh.ref_idx_sym[1]);
    }
}
static void sizes(void)
{
    int skipped[8];uint32_t map[8];int16_t labels[16];
    for(unsigned i=0;i<sizeof(data);i++)data[i]=41+29*i;
    for(unsigned i=0;i<8;i++)map[i]=(5*i+3)%8;
    sc.sh.ctb_addr_in_curr_slice=map;sc.sh.num_ctus_in_curr_slice=8;sc.slice_idx=21;
    nal.skipped_bytes_pos=skipped;frame.tab.slice_idx=labels;frame.tab.sz.ctu_count=16;
    raw.data=data;unit.content_ref=&raw;
    for(unsigned k=0;k<120;k++) {
        sc.eps=NULL;sc.nb_eps=0;
        unsigned n=1+(k%4);
        sh.num_entry_points=n-1;raw.data_size=(k%8)?10+k%42:k%3;raw.header_size=k%10;
        nal.skipped_bytes=k%7;
        for(int i=0;i<nal.skipped_bytes;i++)skipped[i]=raw.header_size+(k+i*7)%33;
        for(unsigned i=0;i<n-1;i++) {
            sh.sh_entry_point_offset_minus1[i]=k%17==0?UINT_MAX-1:(k+7*i)%13;
            sc.sh.entry_point_start_ctu[i]=(i+1)*8/n;
        }
        for(int reuse=0;reuse<2;reuse++) {
            calls=0;fail_alloc=!reuse && k%7==0 ? 0 : -1;
            memset(labels,0xfb,sizeof(labels));
            int r=slice_init_entry_points(&sc,&frame,&nal,&unit);
            printf("entries %u/%d %d %d %d",k,reuse,r,sc.nb_eps,sc.eps!=NULL);
            for(int i=0;i<sc.nb_eps;i++) {
                EntryPoint *e=&sc.eps[i];
                printf(" {%d/%d p%d,%d,%d c%d,%d,%td,%td,%td}",e->ctu_start,e->ctu_end,
                       e->pp[0].size,e->pp[1].size,e->pp[2].size,e->cc.low,e->cc.range,
                       e->cc.bytestream_start?e->cc.bytestream_start-data:-1,
                       e->cc.bytestream?e->cc.bytestream-data:-1,e->cc.bytestream_end?e->cc.bytestream_end-data:-1);
                e->pp[0].size=5;e->pp[1].size=7;e->pp[2].size=9;
            }
            for(unsigned i=0;i<16;i++)printf(" %d",labels[i]);
            putchar('\n');
        }
        av_freep(&sc.eps);sc.nb_eps=0;
    }
}
int main(int argc,char **argv)
{
    setvbuf(stdout,NULL,_IONBF,0);
    sc.sh.r=&sh;
    if(argc==2&&!strcmp(argv[1],"extreme")) references(1);
    else { storage(); references(0); sizes(); }
    return 0;
}
