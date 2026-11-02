#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#include <inttypes.h>
struct record { uint64_t key; uint64_t *data; size_t len; };
extern int call_merge(void*,size_t,uint64_t*,size_t,uint64_t*,size_t,uint64_t,uint64_t,uint64_t);
static uint64_t now(void) {struct timespec t; if(clock_gettime(CLOCK_MONOTONIC,&t))abort();return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
int main(int argc,char**argv){
 if(argc!=4)return 2; size_t n=strtoull(argv[1],0,10),mode=strtoull(argv[2],0,10),reps=strtoull(argv[3],0,10);
 size_t mid=n/2, end=n, ns=n-(mode==1),nd=mode==3?n/2:n, nv=mode==4?n-1:n;
 if(mode==2)mid=n+1,end=n+3;
 struct record *vec=calloc(n,sizeof(*vec));
 uint64_t *src=malloc(ns*sizeof(*src)),*out=malloc(nd*sizeof(*out)),*expect=malloc(nd*sizeof(*expect));
 if(!vec||!src||!out||!expect)return 3;
 for(size_t i=0;i<n;i++) vec[i].key=i<mid?2*i:2*(i-mid)+1;
 for(size_t i=0;i<ns;i++)src[i]=i;
 for(size_t i=0;i<nd;i++)out[i]=expect[i]=UINT64_MAX;
 size_t i=0,j=mid,o=0; int ok=1;
 while(i<mid || j<end){
  if(i<mid && j<end){
   if(i>=ns||j>=ns||src[i]>=nv||src[j]>=nv||o>=nd){ok=0;break;}
   if(vec[src[i]].key<=vec[src[j]].key)expect[o++]=src[i++];else expect[o++]=src[j++];
  }else if(i<mid){
   if(i>=ns||o>=nd){ok=0;break;}expect[o++]=src[i++];
  }else{
   if(j>=ns||o>=nd){ok=0;break;}expect[o++]=src[j++];
  }
 }
 size_t accepted=0;uint64_t t=now();
 for(size_t k=0;k<reps;k++)accepted+=call_merge(vec,nv,src,ns,out,nd,0,mid,end);
 t=now()-t;
 if(accepted!=(ok?reps:0))return 4;
 for(size_t k=0;k<nd;k++)if(out[k]!=expect[k])return 5;
 printf("%" PRIu64 "\n",t);free(vec);free(src);free(out);free(expect);
}
