#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
extern bool vive_copy_between(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
int main(int argc,char **argv) {
  size_t n=strtoul(argv[1],NULL,10);
  long distance=strtol(argv[2],NULL,10);
  size_t source=distance<0?(size_t)-distance:0, dest=distance>0?(size_t)distance:0;
  size_t extent=n+source+dest+9;
  uint8_t *buf=malloc(extent), *want=malloc(extent);
  if (!buf || !want) return 1;
  for(unsigned round=0;round<32;round++) {
    for(size_t k=0;k<extent;k++) buf[k]=(uint8_t)(k*37+round*11+(k>>3));
    memcpy(want,buf,extent);
    for(size_t k=0;k<n;k++) want[dest+k]=want[source+k];
    uint64_t i=0,j=0,last=0,status=0;
    CALLGRIND_TOGGLE_COLLECT;
    bool ok=vive_copy_between(buf,extent,source,source+n,dest,0,&i,&j,&last,&status);
    CALLGRIND_TOGGLE_COLLECT;
    if (!ok || i!=source+n || j!=dest+n || last!=want[dest+n-1] || status || memcmp(want,buf,extent)) return 2;
  }
  free(buf);free(want);
  puts("32 complete frames");
}
