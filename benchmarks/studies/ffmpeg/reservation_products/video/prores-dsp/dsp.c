#include <stddef.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/proresdsp.h"
#include "libavutil/cpu.h"
typedef struct {
    _Alignas(64) int16_t original[64],q[64],block[64],expected_block[64];
    uint16_t pixels[64],*dst;
    unsigned kind;int stride;
} Row;
static uint64_t ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return(uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
static uint32_t u32(const uint8_t *p){return (uint32_t)p[0]|(uint32_t)p[1]<<8|(uint32_t)p[2]<<16|(uint32_t)p[3]<<24;}
int main(int argc,char **argv){
 if(argc!=4)return 2;
 if(!strcmp(argv[1],"portable"))av_force_cpu_flags(0);
 FILE *fp=fopen(argv[2],"rb");if(!fp)return 3;fseek(fp,0,SEEK_END);size_t bytes=ftell(fp);rewind(fp);if(!bytes||bytes%520)return 4;
 size_t n=bytes/520;Row *rows;if(posix_memalign((void**)&rows,64,n*sizeof(*rows)))return 5;
 ProresDSPContext d={0};int bits=0;uint32_t kind=0;uint8_t payload[520];
 for(size_t i=0;i<n;i++){
  Row *r=&rows[i];if(fread(payload,sizeof(payload),1,fp)!=1)return 6;
  r->kind=u32(payload);r->stride=(int32_t)u32(payload+4);
  if(i&&kind!=r->kind)return 7;kind=r->kind;bits=kind<3?10:12;
  memcpy(r->original,payload+8,128);memcpy(r->q,payload+136,128);memcpy(r->pixels,payload+264,128);memcpy(r->expected_block,payload+392,128);
  ptrdiff_t pitch=kind==4?(ptrdiff_t)r->stride*2:(ptrdiff_t)r->stride/2;
  size_t length=(7*llabs(pitch)+32)*2;
  uint16_t *start;if(posix_memalign((void**)&start,64,length))return 8;
  memset(start,0xcd,length);r->dst=start+(pitch<0?7*-pitch:0);
 }
 fclose(fp);ff_proresdsp_init(&d,bits);int reps=atoi(argv[3]);uint64_t elapsed=0,checksum=0;
 for(int rep=-1;rep<reps;rep++){
  for(size_t i=0;i<n;i++)memcpy(rows[i].block,rows[i].original,128);
  uint64_t t=ns();
  for(size_t i=0;i<n;i++){Row *r=&rows[i];(kind==4?d.idct_put_bayer:d.idct_put)(r->dst,r->stride,r->block,r->q);}
  if(rep>=0)elapsed+=ns()-t;
  if(rep==-1){for(size_t i=0;i<n;i++){Row *r=&rows[i];if(memcmp(r->block,r->expected_block,128))return 9;
   ptrdiff_t pitch=kind==4?(ptrdiff_t)r->stride*2:(ptrdiff_t)r->stride/2;
   for(int y=0;y<8;y++)for(int x=0;x<8;x++)if(r->dst[y*pitch+x*(kind==4?2:1)]!=r->pixels[y*8+x])return 10;}}
  else for(size_t i=0;i<n;i++)checksum+=rows[i].dst[0]+(uint16_t)rows[i].block[63];
 }
 printf("%"PRIu64" %zu %"PRIu64" %u\n",elapsed,n*reps,checksum,kind);
 for(size_t i=0;i<n;i++){ptrdiff_t step=kind==4?(ptrdiff_t)rows[i].stride*2:rows[i].stride/2;free(rows[i].dst-(step<0?7*-step:0));}free(rows);
 return 0;
}
