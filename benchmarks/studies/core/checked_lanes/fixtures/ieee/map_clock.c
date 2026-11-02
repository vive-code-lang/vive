#define _GNU_SOURCE
#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#include <xmmintrin.h>

#ifndef MAP_REPETITIONS
#define MAP_REPETITIONS 8192
#endif
enum { elements=8192, bytes=elements*4, repetitions=MAP_REPETITIONS };
static uint8_t input[bytes],expected[bytes],output[bytes];
typedef bool kernel(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
static uint64_t ns(clockid_t id){struct timespec t;assert(!clock_gettime(id,&t));return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
static void clean(void){assert(!fesetround(FE_TONEAREST));assert(!feclearexcept(FE_ALL_EXCEPT));}
int main(int argc,char **argv){
    assert(argc==7);int cpu=atoi(argv[4]),ready=atoi(argv[5]),go=atoi(argv[6]);
    cpu_set_t mask;CPU_ZERO(&mask);assert(!sched_getaffinity(0,sizeof mask,&mask)&&CPU_COUNT(&mask)==1&&CPU_ISSET(cpu,&mask));
    for(size_t i=0;i<elements;i++){float x=(float)(1+i%197)/128.0f;memcpy(input+4*i,&x,4);}
    void *base=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL),*arm=dlopen(argv[2],RTLD_NOW|RTLD_LOCAL);assert(base&&arm);
    kernel *reference=(kernel *)dlsym(base,"vive_roots32"),*fn=(kernel *)dlsym(arm,argv[3]);assert(reference&&fn);
    uint64_t count=0,out=0;clean();assert(reference(input,bytes,expected,bytes,&count)&&count==bytes);unsigned wanted=_mm_getcsr();
    clean();for(int i=0;i<32;i++)assert(fn(input,bytes,output,bytes,&out));
    assert(out==bytes&&wanted==_mm_getcsr()&&!memcmp(output,expected,bytes));
    assert(write(ready,"R",1)==1);char flag;assert(read(go,&flag,1)==1&&flag=='G');close(ready);close(go);
    clean();struct rusage before,after;assert(!getrusage(RUSAGE_THREAD,&before));
    int first=sched_getcpu();uint64_t cpu0=ns(CLOCK_THREAD_CPUTIME_ID),wall0=ns(CLOCK_MONOTONIC_RAW);
    for(int i=0;i<repetitions;i++)assert(fn(input,bytes,output,bytes,&out));
    uint64_t wall1=ns(CLOCK_MONOTONIC_RAW),cpu1=ns(CLOCK_THREAD_CPUTIME_ID);int last=sched_getcpu();
    assert(!getrusage(RUSAGE_THREAD,&after));unsigned got=_mm_getcsr();
    assert(first==cpu&&last==cpu&&out==bytes&&got==wanted&&!memcmp(output,expected,bytes));
    printf("{\"pid\":%d,\"cpu\":%d,\"elements\":%d,\"repetitions\":%d,\"wall_ns\":%" PRIu64 ",\"thread_ns\":%" PRIu64 ",\"mxcsr\":%u,\"bytes\":%" PRIu64 ",\"voluntary\":%ld,\"involuntary\":%ld}\n",
        getpid(),last,elements,repetitions,wall1-wall0,cpu1-cpu0,got,out,after.ru_nvcsw-before.ru_nvcsw,after.ru_nivcsw-before.ru_nivcsw);
}
