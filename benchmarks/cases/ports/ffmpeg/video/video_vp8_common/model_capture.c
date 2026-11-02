// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The capture driver uses the same public decoder and FATE packets as the edge observer.
#define main edge_capture_main
#include "callback_capture.c"
#undef main
#include "libavcodec/vp8data.h"
static FILE *models;
static unsigned inter_index[2];
static struct {int keep;uint8_t key;uint64_t pos,state;uint8_t model[1056];} pending;
static uint64_t logical(const VP8Context *s){
    const VPXRangeCoder *r=&s->c;const uint8_t *base=r->end-s->header_partition_size;
    uint64_t pos=8*(r->buffer-base)+r->bits;
    return (pos<<16)+((uint64_t)r->high<<8)+(r->code_word>>16);
}
static void model(const VP8Context *s,uint8_t *out){
    for(int i=0;i<4;++i)for(int j=0;j<8;++j){
        memcpy(out,s->prob->token[i][vp8_coeff_band_indexes[j][0]],33);out+=33;
    }
}
void bench_vp8_model_begin(VP8Context *s){
    pending.keep=s->keyframe||inter_index[clip_id]++%(clip_id?2:5)==0;if(!pending.keep)return;
    pending.key=s->keyframe;pending.state=logical(s);pending.pos=(pending.state>>16)/8;model(s,pending.model);
}
void bench_vp8_model_end(VP8Context *s){
    if(!pending.keep)return;
    uint64_t next=logical(s),end=((next>>16)+7)/8;
    if(end>(uint64_t)s->header_partition_size)end=s->header_partition_size;
    uint64_t n=end-pending.pos;uint8_t header[22],after[1056];const uint8_t *base=s->c.end-s->header_partition_size;
    header[0]=pending.key;header[1]=clip_id;header[2]=s->mbskip_enabled;header[3]=s->mbskip_enabled?s->prob->mbskip:0xa5;
    AV_WL16(header+4,n);AV_WL64(header+6,pending.state-(pending.pos<<19));AV_WL64(header+14,next-(pending.pos<<19));
    model(s,after);fwrite(header,1,sizeof header,models);fwrite(base+pending.pos,1,n,models);
    fwrite(pending.model,1,sizeof pending.model,models);fwrite(after,1,sizeof after,models);
}
int main(int argc,char **argv){
    if(argc!=5)return 2;models=fopen(argv[3],"wb");FILE *tables=fopen(argv[4],"wb"),*discard=tmpfile();
    if(!models||!tables||!discard)return 3;
    fwrite(ff_vp8_token_update_probs,1,1056,tables);fwrite(vp8_token_default_probs,1,1056,tables);
    for(clip_id=0;clip_id<2;++clip_id){int err=decode(argv[1+clip_id],discard);if(err)return err;}
    int a=fclose(models),b=fclose(tables),c=fclose(discard);return a||b||c;
}
