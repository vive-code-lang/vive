#define _GNU_SOURCE
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef bool (*Row)(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
extern bool vive_captured_value(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
extern bool vive_captured_float(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
static size_t page;
static uint8_t *area(size_t n, uint8_t **base) {
    *base=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (*base==MAP_FAILED || mprotect(*base+page,page,PROT_READ|PROT_WRITE)) abort();
    return *base+2*page-n;
}
static uint32_t load32(const uint8_t *p) {uint32_t x;memcpy(&x,p,4);return x;}
static float fp(uint32_t x) {float f;memcpy(&f,&x,4);return f;}
static int run(int kind,int count,int shape,uint64_t capture,int *refusals) {
    int step=kind?4:1, n=count*step;
    int lengths[3]={n,n,n};
    if(n && shape<3)lengths[shape]--;
    uint8_t *bases[3], *left=area(lengths[0],&bases[0]), *right=area(lengths[1],&bases[1]), *dst=area(lengths[2],&bases[2]);
    uint8_t wanted[196]; memset(wanted,165,sizeof(wanted));memset(dst,165,lengths[2]);
    uint8_t src[196]={0},ref[196]={0};
    for(int i=0;i<count;i++) {
        if(kind){
            uint32_t a[]={0,0x3f800000,0x40000000,0x7fc00011,0x80000000};
            uint32_t b=0x40300000+i;memcpy(src+4*i,&a[i%5],4);memcpy(ref+4*i,&b,4);
        }else{src[i]=(i%3==0)?8:2;ref[i]=(i%3==0)?3:4;}
    }
    memcpy(left,src,lengths[0]);memcpy(right,ref,lengths[1]);
    mprotect(bases[0]+page,page,PROT_READ);mprotect(bases[1]+page,page,PROT_READ);
    bool accepted=true;
    for (int i=0;i<lengths[2];i+=step) {
        if(i+step>lengths[0]||i+step>lengths[1]||i+step>lengths[2]){accepted=false;break;}
        if(kind) {
            if(capture>UINT32_MAX){accepted=false;break;}
            uint32_t a=load32(src+i),b=load32(ref+i),v=fp(a)<fp((uint32_t)capture)?a:b;
            memcpy(wanted+i,&v,4);
        } else {
            uint64_t word=src[i]<ref[i]?capture:src[i];
            if(word>UINT8_MAX){accepted=false;break;}
            wanted[i]=word;
        }
    }
    uint64_t result=UINT64_C(0xa8137fa873305dd6);
    Row apply=kind?vive_captured_float:vive_captured_value;
    bool actual=apply(left,lengths[0],right,lengths[1],dst,lengths[2],capture,&result);
    int wrong=actual!=accepted||memcmp(dst,wanted,lengths[2])||
        result!=(accepted?(uint64_t)lengths[2]:UINT64_C(0xa8137fa873305dd6));
    if(wrong)printf("different kind=%d n=%d shape=%d cap=%"PRIu64" status=%d expected=%d\n",kind,n,shape,capture,actual,accepted);
    if(!accepted)(*refusals)++;
    for(int i=0;i<3;i++)munmap(bases[i],3*page);
    return wrong;
}
int main(void) {
    page=sysconf(_SC_PAGESIZE);int sizes[]={0,1,3,4,7,8,15,16,17,31,32,33};
    uint64_t caps[]={0,1,17,254,255,256,65535,65536,0x3f800000,0x7fc07777,UINT32_MAX,UINT64_C(1)<<32,UINT64_MAX};
    int count=0,errors=0,refusals=0;
    for(int type=0;type<2;type++)for(unsigned s=0;s<sizeof(sizes)/sizeof(sizes[0]);s++)
        for(unsigned c=0;c<sizeof(caps)/sizeof(caps[0]);c++)for(int shape=0;shape<4;shape++){
            errors+=run(type,sizes[s],shape,caps[c],&refusals);count++;
        }
    printf("calls=%d refused=%d different=%d\n",count,refusals,errors);
    return errors!=0;
}
