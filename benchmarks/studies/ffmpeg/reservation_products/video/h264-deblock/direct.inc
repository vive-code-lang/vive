/* Invoke the actual decoder decision helpers with recording H264DSP pixel sinks. */
#include <stdio.h>
#include <time.h>
#include <string.h>
static unsigned char record[8];
static void weak_sink(uint8_t *p,ptrdiff_t stride,int a,int b,int8_t *tc){record[0]=1;record[1]=a;record[2]=b;memcpy(record+3,tc,4);}
static void hard_sink(uint8_t *p,ptrdiff_t stride,int a,int b){record[0]=2;record[1]=a;record[2]=b;}
static uint32_t seed=0x28fd6391U;
static uint32_t next(void){seed=1664525U*seed+1013904223U;return seed;}
static uint64_t tick(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000U+t.tv_nsec;}
int main(int argc,char **argv){
 H264Context h={0};H264SliceContext s={0};
 #define SINK(p) h.h264dsp.p=weak_sink;h.h264dsp.p##_intra=hard_sink
 SINK(h_loop_filter_luma);SINK(v_loop_filter_luma);SINK(h_loop_filter_chroma);SINK(v_loop_filter_chroma);SINK(h_loop_filter_luma_mbaff);SINK(h_loop_filter_chroma_mbaff);
 if(argc==3){
    FILE *f=fopen(argv[1],"rb");if(!f)return 2;fseek(f,0,SEEK_END);size_t bytes=ftell(f);rewind(f);uint8_t *rows=malloc(bytes);if(bytes%8||fread(rows,1,bytes,f)!=bytes)return 2;fclose(f);
    uint64_t sum=0,ncall=0;unsigned repeats=atoi(argv[2]);uint64_t start=tick();
    for(unsigned repeat=0;repeat<repeats;++repeat)for(size_t i=0;i<bytes;i+=8){
        uint8_t *v=rows+i;int16_t bs[4]={v[2],v[3],v[4],v[5]};memset(record,0,sizeof(record));
        if(v[6])filter_mb_edgecv(NULL,16,bs,0,v[0],v[1],&h,v[7]);else filter_mb_edgev(NULL,16,bs,0,v[0],v[1],&h,v[7]);
        sum+=AV_RL64(record);++ncall;
    }
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",sum,ncall,tick()-start);free(rows);return 0;
 }
 for(unsigned row=0;row<187200;++row){
    int na=row%156,nb=(row/156)%156;int16_t bs[8];int force=(next()>>16)%7==0, intra=force||(next()>>20&1);for(int k=0;k<8;++k)bs[k]=force?4:(next()>>29&3);
    int edge=(row/156)%6, spacing=(row/936)%2+1;memset(record,0,sizeof(record));
    if(edge==0)filter_mb_edgev(NULL,16,bs,0,na,nb,&h,intra);
    else if(edge==1)filter_mb_edgeh(NULL,16,bs,0,na,nb,&h,intra);
    else if(edge==2)filter_mb_edgecv(NULL,16,bs,0,na,nb,&h,intra);
    else if(edge==3)filter_mb_edgech(NULL,16,bs,0,na,nb,&h,intra);
    else if(edge==4)filter_mb_mbaff_edgev(&h,NULL,16,bs,spacing,0,na,nb,intra);
    else filter_mb_mbaff_edgecv(&h,NULL,16,bs,spacing,0,na,nb,intra);
    fwrite(record,1,sizeof(record),stdout);
 }
 for(unsigned k=0;k<131072;++k){
    s.list_count=1+(k&1);int lim=k&2?2:4;int a=12,b=4;
    for(int dir=0;dir<2;++dir){s.ref_cache[dir][a]=(int)((next()>>16)%5)-1;s.ref_cache[dir][b]=s.ref_cache[dir][a];
      for(int xy=0;xy<2;++xy){s.mv_cache[dir][a][xy]=(int16_t)(next()>>8);s.mv_cache[dir][b][xy]=s.mv_cache[dir][a][xy]+(int)(next()>>24)%11-5;}}
    if(k&4){int8_t r=s.ref_cache[0][b];s.ref_cache[0][b]=s.ref_cache[1][b];s.ref_cache[1][b]=r;for(int xy=0;xy<2;++xy){int16_t m=s.mv_cache[0][b][xy];s.mv_cache[0][b][xy]=s.mv_cache[1][b][xy];s.mv_cache[1][b][xy]=m;}}
    if(k&8)s.ref_cache[1][b]=(int)((next()>>16)%5)-1;
    if(k%13==0)s.mv_cache[1][b][1]=s.mv_cache[1][a][1];
    putchar(check_mv(&s,a,b,lim));
 }
 return ferror(stdout);
}
