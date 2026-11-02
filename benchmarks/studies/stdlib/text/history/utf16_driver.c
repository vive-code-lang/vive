#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_utf16_work(uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char** argv) {
  if(argc!=4)return 2;
  uint64_t h;
  if(!vive_utf16_work(strtoull(argv[1],0,10),strtoull(argv[2],0,10),strtoull(argv[3],0,10),&h))return 1;
  printf("%" PRIu64 "\n",h);
}
