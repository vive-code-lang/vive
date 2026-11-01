/* Guarded host admission observer; no Source decisions embedded. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
extern unsigned vive_byte_calls;
extern bool vive_alias(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
int main(int argc,char **argv){
 if(argc!=2)return 2;
 char *end;unsigned long which=strtoul(argv[1],&end,10);
 if(*end||which>9)return 2;
 size_t page=(size_t)sysconf(_SC_PAGESIZE);
 uint8_t *region=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
 if(region==MAP_FAILED||mprotect(region+page,page,PROT_READ|PROT_WRITE))return 3;
 uint8_t *data=region+page;
 const uint8_t expected[4]={1,2,3,4};memcpy(data,expected,4);
 if(mprotect(data,page,PROT_READ))return 3;
 uint64_t a=UINT64_MAX,b=UINT64_MAX-1,*out0=&a,*out1=&b,first=1,last=3;
 const uint8_t *input=data;size_t count=4;
 switch(which){
 case 0:break;
 case 1:out1=out0;break;
 case 2:out0=(uint64_t *)data;break;
 case 3:out1=(uint64_t *)data;break;
 case 4:out0=NULL;break;
 case 5:out1=NULL;break;
 case 6:input=NULL;break;
 case 7:input=NULL;count=0;first=0;last=0;break;
 case 8:input=(const uint8_t *)&a;count=0;first=1;last=1;break;
 case 9:input=(const uint8_t *)(UINTPTR_MAX-3);count=8;break;
 }
 bool ok=vive_alias(input,count,first,last,out0,out1);
 if(!ok&&(a!=UINT64_MAX||b!=UINT64_MAX-1))return 4;
 if(memcmp(data,expected,4))return 5;
 printf("{\"ok\":%s,\"words\":[",ok?"true":"false");
 if(ok)printf("%" PRIu64 ",%" PRIu64,a,b);
 printf("],\"host_calls\":%u}\n",vive_byte_calls);
 if(munmap(region,3*page))return 3;
 return 0;
}
