#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include "wmall.h"
extern int ff_wma_get_frame_len_bits(int,int,unsigned);
int main(void) {
  int rates[]={INT_MIN,-1,0,8000,15999,16000,16001,22049,22050,22051,31999,32000,32001,
               47999,48000,48001,95999,96000,96001,192000,INT_MAX};
  int versions[]={-1,0,1,2,3,4,INT_MAX}; unsigned count=0;
  for(unsigned i=0;i<sizeof(rates)/sizeof(rates[0]);++i)for(unsigned j=0;j<7;++j)
    for(unsigned f=0;f<0x200;++f){
      uint64_t result;
      if(!vive_wma_frame_len_bits((uint64_t)(int64_t)rates[i],(uint64_t)(int64_t)versions[j],f,&result) ||
          result!=(unsigned)ff_wma_get_frame_len_bits(rates[i],versions[j],f)) return 1;
      count++;
    }
  printf("%u equal WMA frame sizing results\n",count); return 0;
}
