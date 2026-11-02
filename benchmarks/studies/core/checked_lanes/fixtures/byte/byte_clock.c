#define _GNU_SOURCE
#include <dlfcn.h>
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
enum { elements=8192 };
#ifndef SUM_REPETITIONS
#define SUM_REPETITIONS 8192
#define EARLY_REPETITIONS 1048576
#endif
static uint8_t top[elements],bottom[elements],output[elements],expected[elements];
typedef bool kernel(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
static void require(bool ok,const char *what){if(!ok){fprintf(stderr,"failed %s\n",what);exit(2);}}
static uint64_t ns(clockid_t id){struct timespec t;require(clock_gettime(id,&t)==0,"clock");return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
static bool run(kernel *f,uint8_t *d){return f(top,elements,bottom,elements,d,elements,0,0,0,elements,77);}
int main(int argc,char **argv){
    require(argc==8,"arguments");const char *mode=argv[4];int cpu=atoi(argv[5]),ready=atoi(argv[6]),go=atoi(argv[7]);
    cpu_set_t mask;CPU_ZERO(&mask);require(!sched_getaffinity(0,sizeof mask,&mask)&&CPU_COUNT(&mask)==1&&CPU_ISSET(cpu,&mask),"affinity");
    size_t stop=elements;int repetitions=SUM_REPETITIONS;
    for(size_t i=0;i<elements;i++){top[i]=(i*17+3)%64;bottom[i]=(i*31+7)%64;}
    if(!strcmp(mode,"middle")){stop=elements/2;top[stop]=77;}
    else if(!strcmp(mode,"first")){stop=0;top[0]=252;bottom[0]=11;repetitions=EARLY_REPETITIONS;}
    else require(!strcmp(mode,"full"),"scenario");
    bool want=stop==elements;
    void *old=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL),*new=dlopen(argv[2],RTLD_NOW|RTLD_LOCAL);
    require(old&&new,"dlopen");
    kernel *oracle=(kernel *)dlsym(old,"vive_combine"),*fn=(kernel *)dlsym(new,argv[3]);require(oracle&&fn,"symbols");
    memset(expected,199,elements);memset(output,199,elements);require(run(oracle,expected)==want,"oracle status");
    for(size_t i=0;i<elements;i++)require(expected[i]==(i<stop?(uint8_t)(top[i]+bottom[i]):199),"oracle prefix");
    for(int i=0;i<32;i++)require(run(fn,output)==want,"warm status");
    require(!memcmp(output,expected,elements),"warm output");
    require(write(ready,"R",1)==1,"ready");char flag;require(read(go,&flag,1)==1&&flag=='G',"go");close(ready);close(go);
    struct rusage before,after;require(!getrusage(RUSAGE_THREAD,&before),"rusage before");
    int first=sched_getcpu();uint64_t thread0=ns(CLOCK_THREAD_CPUTIME_ID),wall0=ns(CLOCK_MONOTONIC_RAW);
    for(int i=0;i<repetitions;i++){
        bool status=run(fn,output);
        if(status!=want){fprintf(stderr,"timed status\n");return 2;}
    }
    uint64_t wall1=ns(CLOCK_MONOTONIC_RAW),thread1=ns(CLOCK_THREAD_CPUTIME_ID);int last=sched_getcpu();
    require(!getrusage(RUSAGE_THREAD,&after),"rusage after");
    require(first==cpu&&last==cpu&&!memcmp(output,expected,elements),"timed output and affinity");
    printf("{\"pid\":%d,\"cpu\":%d,\"elements\":%d,\"repetitions\":%d,\"wall_ns\":%" PRIu64 ",\"thread_ns\":%" PRIu64 ",\"ok\":%s,\"written\":%zu,\"voluntary\":%ld,\"involuntary\":%ld}\n",
      getpid(),last,elements,repetitions,wall1-wall0,thread1-thread0,want?"true":"false",stop,after.ru_nvcsw-before.ru_nvcsw,after.ru_nivcsw-before.ru_nivcsw);
}
