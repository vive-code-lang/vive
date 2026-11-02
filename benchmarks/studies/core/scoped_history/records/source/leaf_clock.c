#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef bool (*shape_fn)(const uint8_t*,size_t,uint64_t*);
typedef bool (*field_fn)(const uint8_t*,size_t,const uint8_t*,size_t,uint64_t,uint64_t,uint64_t*);
#define SHAPE(name) extern bool name##_links(const uint8_t*,size_t,uint64_t*)
#define FIELD(name,proc) extern bool name##_##proc(const uint8_t*,size_t,const uint8_t*,size_t,uint64_t,uint64_t,uint64_t*)
#define ARM(name) SHAPE(name);FIELD(name,last_field);FIELD(name,root_partial);FIELD(name,last_record)
ARM(base);ARM(room);ARM(opt);ARM(rust);ARM(cpp);
static uint64_t ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
int main(int ac,char**av){
    if(ac!=6)return 2;
    unsigned arm=strtoul(av[1],0,10),proc=strtoul(av[2],0,10);
    size_t rows=strtoull(av[3],0,10),reps=strtoull(av[5],0,10),width=proc?6:12,n=rows*width;
    uint8_t* data=malloc(n+80);for(size_t i=0;i<n+80;i++)data[i]=(uint8_t)(i*71+23);
    size_t lens[32];for(unsigned i=0;i<32;i++){
        size_t visible=n;
        if(!strcmp(av[4],"short-first"))visible=n>5?n-5:0;
        if(!strcmp(av[4],"short-second"))visible=n>2?n-2:0;
        if(!strcmp(av[4],"early"))visible=2;
        lens[i]=visible+(proc?i%3:0);
    }
    const shape_fn shapes[]={base_links,room_links,opt_links,rust_links,cpp_links};
    const field_fn fields[][3]={{base_last_field,base_root_partial,base_last_record},{room_last_field,room_root_partial,room_last_record},{opt_last_field,opt_root_partial,opt_last_record},{rust_last_field,rust_root_partial,rust_last_record},{cpp_last_field,cpp_root_partial,cpp_last_record}};
    uint64_t sum=0,v=0,start=ns();bool ok=true;
    if(!proc){shape_fn f=shapes[arm];for(size_t i=0;i<reps;i++){unsigned ix=i&31;ok&=f(data+(ix&7),lens[ix],&v);sum+=v;}}
    else{field_fn f=fields[arm][proc-1];for(size_t i=0;i<reps;i++){unsigned ix=i&31;uint64_t p=ix%3;ok&=f(data+(ix&7),lens[ix],NULL,0,p,n+p,&v);sum+=v;}}
    uint64_t clock=ns()-start;free(data);if(!ok)return 1;printf("%llu %zu %llu\n",(unsigned long long)clock,reps,(unsigned long long)sum);
    return 0;
}
