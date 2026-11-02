#include <assert.h>
#include <dlfcn.h>
#include <fenv.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>
#include <valgrind/callgrind.h>

#ifndef ELEMENTS
#define ELEMENTS 8192
#endif
#ifndef LOOPS
#define LOOPS 16
#endif
enum { elements=ELEMENTS, loops=LOOPS };
typedef bool separate(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
typedef bool captured(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
static uint8_t source[elements*8],result[elements*8],expected[elements*8];
static bool call(void *fn,int ctx,size_t n,uint8_t *dst,uint64_t word,uint64_t *out){
    if(ctx)return ((captured *)fn)(source,n,dst,n,word,out);
    return ((separate *)fn)(source,n,dst,n,out);
}
static void clean(void){assert(!fesetround(FE_TONEAREST));assert(!feclearexcept(FE_ALL_EXCEPT));}
int main(int argc,char **argv){
    assert(argc==6);const char *root=argv[3];int mode=atoi(argv[5]);
    int width=(!strcmp(root,"quotient") || !strcmp(root,"roots64"))?8:4;
    int ctx=!strcmp(root,"chain")||!strcmp(root,"quotient");
    size_t n=elements*width;uint64_t context=width==4?UINT64_C(0x3ea00000):UINT64_C(0x3fd4000000000000);
    for(size_t i=0;i<elements;i++){
        if(width==4){float x=(float)(1+i%197)/128.0f;memcpy(source+4*i,&x,4);}
        else {double x=(double)(1+i%197)/128.0;memcpy(source+8*i,&x,8);}
    }
    if(mode){
        uint64_t nan=width==4?UINT64_C(0x7fc12345):UINT64_C(0x7ff8123456789abc);
        if(mode==4)context=nan;
        else{size_t pos=mode==1?0:mode==2?elements/2:elements-1;memcpy(source+pos*width,&nan,width);}
    }
    char name[80];snprintf(name,sizeof name,"vive_%s",root);
    void *a=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL),*b=dlopen(argv[2],RTLD_NOW|RTLD_LOCAL);assert(a&&b);
    void *reference=dlsym(a,name),*candidate=dlsym(b,argv[4]);assert(reference&&candidate);
    uint64_t old=0,new=0;clean();assert(call(reference,ctx,n,expected,context,&old));unsigned flags=_mm_getcsr();
    clean();CALLGRIND_START_INSTRUMENTATION;
    for(int i=0;i<loops;i++)assert(call(candidate,ctx,n,result,context,&new));
    CALLGRIND_STOP_INSTRUMENTATION;
    if(old!=new||new!=n||memcmp(expected,result,n)||flags!=_mm_getcsr()){
        fprintf(stderr,"unequal %s %s %d written %llu/%llu mxcsr %x/%x memcmp %d\n",root,argv[4],mode,
            (unsigned long long)old,(unsigned long long)new,flags,_mm_getcsr(),memcmp(expected,result,n));return 1;
    }
    printf("%u outputs mode %d, bytes status and sticky flags equal\n",elements*loops,mode);return 0;
}
