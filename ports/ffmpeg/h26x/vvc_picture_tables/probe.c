/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
static VVCFrameContext f;
static VVCContext decoder;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw;
static int calls,refusal,fresh,frees,pools,unsafe,record;
static struct { void *p;size_t size; } live[384];
static int last,plane_leak,orphan_visits;

static void *allocate(size_t size,int zero)
{
    if(record)printf(" %c%zu",zero?'z':'m',size);
    if(calls++==refusal)return NULL;
    void *p=av_malloc(size);
    if(!p)abort();
    memset(p,zero?0:0xa5,size);
    int i=0;while(i<last&&live[i].p)i++;
    if(i==last)last++;
    if(last>384)abort();
    live[i].p=p;live[i].size=size;fresh++;
    return p;
}
void *probe_malloc(size_t size){return allocate(size,0);}
void *probe_mallocz(size_t size){return allocate(size,1);}
void probe_freep(void *slot)
{
    void *p=*(void **)slot;
    if(p) {
        int i=0;while(i<last&&live[i].p!=p)i++;
        if(i==last)abort();live[i].p=NULL;frees++;
    }
    av_freep(slot);
}
AVRefStructPool *probe_pool(size_t size,unsigned flags)
{
    if(record)printf(" pool%zu/%u",size,flags);pools++;
    return calls++==refusal?NULL:av_refstruct_pool_alloc(size,flags);
}
void probe_free_cus(CodingUnit **cu)
{
    int bounded=0;
    for(int i=0;i<last;i++) {
        if(live[i].p==f.tab.cus && (uintptr_t)cu >= (uintptr_t)live[i].p &&
           (uintptr_t)cu+sizeof(*cu) <= (uintptr_t)live[i].p+live[i].size) bounded=1;
    }
    if(!bounded) {orphan_visits++;return;}
    if(*cu!=NULL)unsafe++;
    *cu=NULL;
}
static void shape(int nx,int ny,int side,int colour,int depth,int ibc)
{
    f.ps.sps=&sps;f.ps.pps=&pps;sps.r=&raw;
    sps.ctb_size_y=side;sps.ctb_log2_size_y=side==32?5:6;
    sps.pixel_shift=depth>8;sps.bit_depth=depth;raw.sps_chroma_format_idc=colour;raw.sps_ibc_enabled_flag=ibc;
    sps.hshift[1]=sps.hshift[2]=colour==1||colour==2;
    sps.vshift[1]=sps.vshift[2]=colour==1;
    pps.ctb_width=nx;pps.ctb_height=ny;pps.ctb_count=nx*ny;pps.width=nx*side-3;pps.height=ny*side-1;
    pps.min_cb_width=(pps.width+7)/8;pps.min_cb_height=(pps.height+7)/8;
    pps.min_pu_width=(pps.width+3)/4;pps.min_pu_height=(pps.height+3)/4;
    pps.min_tu_width=pps.min_pu_width;pps.min_tu_height=pps.min_pu_height;
}
static void contents(void)
{
    int ib=f.tab.sz.ibc_buffer_width;
    printf(" sz%d/%d cb%d pu%d tu%d %dx%d c%d/%d ib%d pools%d/%d",f.tab.sz.ctu_count,f.tab.sz.ctu_size,
           f.tab.sz.pic_size_in_min_cb,f.tab.sz.pic_size_in_min_pu,f.tab.sz.pic_size_in_min_tu,
           f.tab.sz.width,f.tab.sz.height,f.tab.sz.chroma_format_idc,f.tab.sz.pixel_shift,ib,
           f.rpl_tab_pool!=NULL,f.tab_dmvr_mvf_pool!=NULL);
    if(!f.tab.sz.ctu_count)return;
    printf(" value%d/%d/%d/%d/%d/%d/%d/%d",f.tab.imf[0],f.tab.iaf[0],f.tab.skip[0],f.tab.msf[0],
           f.tab.tu_coded_flag[1][0],f.tab.bs[0][2][0],f.tab.msm[0][0],f.tab.ispmf[0]);
    printf(" slice%d/%d",f.tab.slice_idx[0],f.tab.slice_idx[f.tab.sz.ctu_count-1]);
}
static void exercise(void)
{
    for(int k=0;k<16;k++) {
        memset(&f,0,sizeof(f));shape(1+k%3,1,32<<(k&1),k%4,k&1?10:8,k%3==0);
        calls=fresh=frees=pools=unsafe=0;refusal=-1;record=1;
        printf("prepare %d",k);int result=pic_arrays_init(&decoder,&f);record=0;
        printf(" =>%d",result);contents();
        for(int i=0;i<last;i++)if(live[i].p && live[i].size)memset(live[i].p,0x55,live[i].size);
        memset(f.tab.cus,0,pps.ctb_count*sizeof(*f.tab.cus));
        ff_vvc_per_frame_init(&f);printf(" zero");contents();
        pic_arrays_free(&f);printf(" closed%d/%d\n",fresh,frees);
    }
}
static void repairs(void)
{
    memset(&f,0,sizeof(f));refusal=-1;shape(1,1,32,1,8,1);pic_arrays_init(&decoder,&f);
    calls=fresh=frees=pools=0;int r=pic_arrays_init(&decoder,&f);
    printf("reuse %d alloc%d frees%d\n",r,fresh,frees);
    shape(1,1,32,0,8,0);pic_arrays_init(&decoder,&f);
    printf("mono sao%d/%d alf%d/%d\n",f.tab.sao_pixel_buffer_h[1]!=NULL,f.tab.sao_pixel_buffer_v[2]!=NULL,
           f.tab.alf_pixel_buffer_h[1][0]!=NULL,f.tab.alf_pixel_buffer_v[2][1]!=NULL);
    pic_arrays_free(&f);plane_leak=0;
    for(int i=0;i<last;i++)if(live[i].p){plane_leak++;av_free(live[i].p);live[i].p=NULL;}
    printf("orphan %d\n",plane_leak);
    memset(&f,0,sizeof(f));shape(1,1,32,1,8,0);pic_arrays_init(&decoder,&f);
    shape(2,1,32,1,8,0);calls=0;refusal=1;unsafe=0;r=pic_arrays_init(&decoder,&f);
    /* Inspect the old number of owners safely after failing the second allocation. */
    pic_arrays_free(&f);printf("failure %d uninitialized-owners%d\n",r,unsafe);
    refusal=-1;
    memset(&f,0,sizeof(f));shape(3,2,32,1,8,0);pic_arrays_init(&decoder,&f);
    shape(1,1,32,1,8,0);calls=0;refusal=1;unsafe=orphan_visits=0;r=pic_arrays_init(&decoder,&f);
    pic_arrays_free(&f);
    printf("shrink %d uninitialized-owners%d out-of-storage%d\n",r,unsafe,orphan_visits);
    refusal=-1;
}
int main(int argc,char **argv)
{
    if(argc==2&&!strcmp(argv[1],"repairs"))repairs();else exercise();
    return 0;
}
