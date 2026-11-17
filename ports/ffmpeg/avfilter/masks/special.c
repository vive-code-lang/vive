/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compare signed zeros, subnormals, NaN payloads and sticky flags. */
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/frame.h"
#include "libavutil/pixfmt.h"
static const uint32_t values[]={0,0x80000000,1,0x80000001,0x3f000000,0x3f800000,0x3f800001,0xbf800000,0x40490fdc,0x7f7fffff,0x7f800000,0xff800000,0x7fc12345,0x7fa12345};
int main(int argc,char **argv){
 const char *name=argv[1]; int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
 for(int m=0;m<4;m++)for(int variant=0;variant<4;variant++){
  AVFilterGraph *g=avfilter_graph_alloc();g->nb_threads=1;AVFilterContext *source[3],*sink,*filter;
  if(avfilter_graph_create_filter(&filter,avfilter_get_by_name(name),"mask",NULL,NULL,g)<0)return 2;
  if(avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"out",NULL,NULL,g)<0)return 3;
  if(avfilter_link(filter,0,sink,0)<0)return 4;
  for(int i=0;i<3;i++){
   if(avfilter_graph_create_filter(&source[i],avfilter_get_by_name("buffer"),"input","video_size=31x3:pix_fmt=grayf32le:time_base=1/25:sar=1/1",NULL,g)<0)return 5;
   if(avfilter_link(source[i],0,filter,i)<0)return 6;
  }
  if(avfilter_graph_config(g,NULL)<0)return 7;
  for(int i=0;i<3;i++){
   AVFrame *f=av_frame_alloc();f->format=AV_PIX_FMT_GRAYF32LE;f->width=31;f->height=3;f->pts=0;
   if(av_frame_get_buffer(f,0)<0)return 8;
   for(int y=0;y<3;y++)for(int x=0;x<31;x++){uint32_t bits=values[(x*(i+1)+y+variant*(i+3))%14];memcpy(f->data[0]+y*f->linesize[0]+x*4,&bits,4);}
   if(av_buffersrc_add_frame(source[i],f)<0)return 9;av_frame_free(&f);
  }
  fesetround(modes[m]);feclearexcept(FE_ALL_EXCEPT);AVFrame *f=av_frame_alloc();int ret=av_buffersink_get_frame(sink,f);int flags=fetestexcept(FE_ALL_EXCEPT);
  if(ret<0)return 10;fwrite(&flags,sizeof(flags),1,stdout);
  for(int y=0;y<3;y++)fwrite(f->data[0]+y*f->linesize[0],4,31,stdout);
  av_frame_free(&f);avfilter_graph_free(&g);fesetround(FE_TONEAREST);
 }return 0;
}
