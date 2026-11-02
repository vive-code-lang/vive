#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include "hf_measure.h"
_Thread_local HFSpan *hf_top;
HFAccum hf_data[HF_TOTAL];
static const char *names[]={"frame_decode","frame_encode","huffman_length_model","canonical_codes","length_runs_read","length_runs_write","vlc_table","joint_table","table_other","adaptive_state","entropy_422","entropy_gray","entropy_planes","entropy_bgr","left_prediction","median_prediction","plane_prediction","word_swap","packet_finish"};
static int order(const void *a,const void *b){uint64_t x=*(const uint64_t*)a,y=*(const uint64_t*)b;return(x>y)-(x<y);}
__attribute__((destructor)) static void hf_report(void){
    uint64_t v[127];for(int i=0;i<127;i++){uint64_t a=hf_ns();__asm__ volatile("":::"memory");v[i]=hf_ns()-a;}
    qsort(v,127,sizeof(*v),order);fprintf(stderr,"HF empty %llu\n",(unsigned long long)v[63]);
    for(int i=0;i<HF_TOTAL;i++)if(hf_data[i].contacts)fprintf(stderr,"HF %s %llu %llu %llu\n",names[i],(unsigned long long)hf_data[i].contacts,(unsigned long long)hf_data[i].inclusive,(unsigned long long)hf_data[i].exclusive);
}
