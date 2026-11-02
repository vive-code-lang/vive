#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef bool encoder(uint8_t*,size_t,uint8_t*,size_t,const uint8_t*,size_t,const uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
extern encoder base_encode, trial_encode;
typedef struct { unsigned char state[80], output[544]; uint64_t used; } observation;
static void field(unsigned char *p,unsigned value){for(int i=0;i<4;i++)p[i]=(unsigned char)(value>>(8*i));}
int main(void){
  unsigned total=0,success=0,refused=0,partial=0;
  const unsigned sn[]={0,47,48,64},dn[]={0,1,2,8,32,256,512},counts[]={0,1,5,32};
  for(unsigned ns=0;ns<4;ns++) for(unsigned nd=0;nd<7;nd++) for(unsigned ni=0;ni<4;ni++)
  for(unsigned cut=0;cut<4;cut++) for(unsigned stereo=0;stereo<2;stereo++) for(unsigned big=0;big<2;big++)
  for(unsigned pat=0;pat<3;pat++) for(unsigned align=0;align<2;align++){
    const unsigned n=counts[ni],need=4*n, deficit=need?need-1:0;
    const unsigned nl=cut&1?deficit:need,nr=cut&2?deficit:need;
    unsigned char left[132]={0}, right[132]={0}; observation start;
    memset(&start,0,sizeof start); memset(start.output,0xb3,sizeof start.output);start.used=UINT64_C(0xfedcba9876543210);
    if(pat){field(start.state+align+24,16*pat+3);field(start.state+align+36,31*pat);}
    for(unsigned i=0;i<n;i++){field(left+align+4*i,pat==0?0:pat==1?i*0x9e3779b9U:-(2*i+1));field(right+align+4*i,pat==0?0:pat==1?-(5*i+9):7*i);}
    observation a=start,b=start;
    bool x=base_encode(a.state+align,sn[ns],a.output+align,dn[nd],left+align,nl,right+align,nr,n,stereo,big,&a.used);
    bool y=trial_encode(b.state+align,sn[ns],b.output+align,dn[nd],left+align,nl,right+align,nr,n,stereo,big,&b.used);
    if(x!=y||memcmp(&a,&b,sizeof a)){fprintf(stderr,"mismatch %u %u %u %u %u %u %u %u\n",ns,nd,n,cut,stereo,big,pat,align);return 1;}
    total++;if(x)success++;else{refused++;if(memcmp(&a,&start,sizeof a))partial++;}
  }
  printf("%u cases %u accepted %u refused %u refusals with changed caller storage\n",total,success,refused,partial);
}
