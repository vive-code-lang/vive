#include <assert.h>
#include <dlfcn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
enum { width=1920,height=1080,pixels=width*height };
#ifndef ROW_COUNT
#define ROW_COUNT height
#endif
static uint8_t top[pixels],bottom[pixels],output[pixels],expected[pixels];
typedef bool kernel(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
static void load_first(const char *path,uint8_t *dest,int frames){FILE *f=fopen(path,"rb");assert(f);assert(!fseek(f,0,SEEK_END)&&ftell(f)==(long)frames*pixels);rewind(f);assert(fread(dest,1,pixels,f)==pixels);assert(!fclose(f));}
int main(int argc,char **argv){
    assert(argc==7);load_first(argv[1],top,4);load_first(argv[2],bottom,1);
    void *h=dlopen(argv[3],RTLD_NOW|RTLD_LOCAL),*controls=dlopen(argv[5],RTLD_NOW|RTLD_LOCAL);
    if(!h||!controls){fprintf(stderr,"%s\n",dlerror());return 2;}
    kernel *fn=(kernel *)dlsym(h,argv[4]),*original=(kernel *)dlsym(controls,"checked_stock_c_xor");assert(fn&&original);
    bool sum=!strcmp(argv[6],"sum");
    if(sum){for(size_t i=0;i<pixels;i++){top[i]&=63;bottom[i]&=63;expected[i]=top[i]+bottom[i];}}
    else for(size_t y=0;y<ROW_COUNT;y++){size_t i=y*width;assert(original(top+i,width,bottom+i,width,expected+i,width,0,0,0,width,UINT64_MAX));}
    CALLGRIND_START_INSTRUMENTATION;
    for(size_t y=0;y<ROW_COUNT;y++){
        size_t i=y*width;
        assert(fn(top+i,width,bottom+i,width,output+i,width,0,0,0,width,UINT64_MAX));
    }
    CALLGRIND_STOP_INSTRUMENTATION;
    assert(!memcmp(output,expected,ROW_COUNT*width));printf("%d pixels %s full bytes matched\n",ROW_COUNT*width,argv[6]);
    return 0;
}
