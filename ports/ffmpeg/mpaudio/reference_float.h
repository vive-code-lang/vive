/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only capture inside the unchanged arithmetic of the original float decoder. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
void mpa_probe_begin(void);
void mpa_probe_end(void);
void mpa_packet(int64_t, int);
static FILE *meta_sink,*spec_sink,*exp_sink;
static int64_t current_offset;
static int index_packet,current_size;
void mpa_probe_begin(void) {
    meta_sink=fopen(getenv("SPECTRAL_META"),"w");
    spec_sink=fopen(getenv("SPECTRAL_DATA"),"wb");
    exp_sink=fopen(getenv("SPECTRAL_EXP"),"wb");
    av_assert0(meta_sink && spec_sink && exp_sink);
}
void mpa_probe_end(void) { fclose(meta_sink);fclose(spec_sink);fclose(exp_sink);meta_sink=NULL; }
void mpa_packet(int64_t pos,int size) { current_offset=pos;current_size=size;++index_packet; }
static void record_spectrum(const char *stage,const MPADecodeContext *s,const GranuleDef *g,int gr,int ch,const int16_t *exp,const float *values) {
    if (!meta_sink) return;
    long at=ftell(spec_sink), exp_at=exp?ftell(exp_sink):-1;
    uint8_t data[4];
    for (int i=0;i<576;i++) {
        AV_WL32(data,AV_RN32A(values+i));
        av_assert0(fwrite(data,1,4,spec_sink)==4);
        if (exp) {
            AV_WL16(data,(uint16_t)exp[i]);
            av_assert0(fwrite(data,1,2,exp_sink)==2);
        }
    }
    fprintf(meta_sink,"{\"input\":%s,\"packet\":%d,\"offset\":%"PRId64",\"size\":%d,\"stage\":\"%s\","
         "\"gr\":%d,\"ch\":%d,\"channels\":%d,\"rate_index\":%d,\"lsf\":%d,\"mode\":%d,\"mode_ext\":%d,"
         "\"block\":%d,\"mixed\":%d,\"gain\":%d,\"scalefac_compress\":%d,\"scalefac_scale\":%d,"
         "\"preflag\":%d,\"scfsi\":%d,\"short_start\":%d,\"long_end\":%d,\"subgain\":[%d,%d,%d],"
         "\"part\":%d,\"spectral_byte\":%ld,\"exponents_byte\":%ld,\"scalefactors\":[",
         getenv("SPECTRAL_INPUT"),index_packet,current_offset,current_size,stage,gr,ch,s->nb_channels,s->sample_rate_index,
         s->lsf,s->mode,s->mode_ext,g->block_type,g->switch_point,g->global_gain,g->scalefac_compress,g->scalefac_scale,
         g->preflag,g->scfsi,g->short_start,g->long_end,g->subblock_gain[0],g->subblock_gain[1],g->subblock_gain[2],
         g->part2_3_length,at,exp_at);
    for (int i=0;i<40;i++) fprintf(meta_sink,"%s%u",i?",":"",g->scale_factors[i]);
    fputs("]}\n",meta_sink);
}
