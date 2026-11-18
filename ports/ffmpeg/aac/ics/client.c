/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Capture AAC window state inside the registered decoder and its synchronous diagnostics. */
#include <stdio.h>
#include "libavutil/internal.h"
#include "libavcodec/aac/aacdec.c"
#define ICS_WORDS 168
static const uint16_t *const *const ics_offsets[] = {
    ff_swb_offset_1024, ff_swb_offset_128, ff_swb_offset_960, ff_swb_offset_120,
    ff_swb_offset_512, ff_swb_offset_480
};
static const uint8_t *const ics_counts[] = {
    ff_aac_num_swb_1024, ff_aac_num_swb_128, ff_aac_num_swb_960, ff_aac_num_swb_120,
    ff_aac_num_swb_512, ff_aac_num_swb_480
};
static void channel_words(const IndividualChannelStream *ics, int index, uint32_t h[ICS_WORDS])
{
    uint32_t initial[] = {ics->max_sfb, ics->window_sequence[0], ics->window_sequence[1],
        ics->use_kb_window[0], ics->use_kb_window[1], ics->num_window_groups, ics->prev_num_window_groups,
        ics->num_windows, ics->num_swb, ics->tns_max_bands, ics->predictor_present,
        ics->predictor_initialized, ics->predictor_reset_group, ics->ltp.present, ics->ltp.lag, 0};
    memset(h,0xff,ICS_WORDS*sizeof(*h));
    memcpy(h,initial,sizeof(initial));
    memcpy(&h[15],&ics->ltp.coef,sizeof(h[15]));
    h[16]=h[17]=0;
    if (ics->swb_offset) {
        for (int t=0;t<6;t++) {
            if (ics->swb_offset==ics_offsets[t][index]) h[16]|=1U<<t;
            for (int r=0;r<13;r++)
                if (ics->swb_offset==ics_offsets[t][r]) h[17]=ics_counts[t][r]+1;
        }
    }
    av_assert0(h[17]<=53);
    for (int i=0;i<8;i++) h[18+i]=ics->group_len[i];
    for (int i=0;i<41;i++) h[26+i]=ics->prediction_used[i];
    for (int i=0;i<MAX_LTP_LONG_SFB;i++) h[67+i]=ics->ltp.used[i];
    for (int i=0;i<8;i++) h[107+i]=ics->window_clipping[i];
    for (int i=0;i<h[17];i++) h[115+i]=ics->swb_offset[i];
}

static AACDecContext *active;
static IndividualChannelStream *channel;
static GetBitContext *wire;
static uint32_t events[4][3+ICS_WORDS];
static unsigned event_count, mutation;

static void callback(void *ctx,int level,const char *fmt,va_list args)
{
    char text[128];
    vsnprintf(text,sizeof(text),fmt,args);
    int reason=strstr(text,"Reserved bit")?1:strstr(text,"AAC LD is only defined")?2:
               strstr(text,"Invalid Predictor")?3:strstr(text,"Prediction is not")?4:
               strstr(text,"LTP in ER")?5:strstr(text,"exceeds limit")?6:0;
    if (!reason) return;
    av_assert0(event_count<4);
    uint32_t *h=events[event_count++];
    h[0]=reason;h[1]=get_bits_count(wire);h[2]=active->oc[1].m4ac.sampling_index;
    channel_words(channel,h[2],h+3);
    if (mutation==1 && reason==1)
        active->avctx->err_recognition^=AV_EF_BITSTREAM;
    if (mutation==2 && reason==1) {
        skip_bits_long(wire,1);
        active->oc[1].m4ac.frame_length_short=!active->oc[1].m4ac.frame_length_short;
        active->oc[1].m4ac.sampling_index=(active->oc[1].m4ac.sampling_index+3)%13;
        active->oc[1].m4ac.object_type=AOT_ER_AAC_ELD;
        channel->use_kb_window[0]=3;channel->window_sequence[0]=3;channel->num_window_groups=7;
    }
    if (mutation==3) {
        channel->num_swb=-1;channel->max_sfb=31;channel->group_len[7]=0x6b;
        if (reason==2) channel->window_sequence[1]=2;
    }
}
static void word(uint32_t v) {uint8_t b[4];AV_WL32(b,v);fwrite(b,1,sizeof(b),stdout);}
int main(void)
{
    active=av_mallocz(sizeof(*active));active->avctx=avcodec_alloc_context3(NULL);
    av_log_set_callback(callback);
    char line[512];
    while (fgets(line,sizeof(line),stdin)) {
        int aot,rate,short_frame,original_seq,prev,pred,strict,fixed,start,limit,mode,n;
        if (sscanf(line,"%d %d %d %d %d %d %d %d %d %d %d %n",
                   &aot,&rate,&short_frame,&original_seq,&prev,&pred,&strict,&fixed,&start,&limit,&mode,&n)!=11) return 2;
        const char *hex=line+n;int bytes=strcspn(hex," \r\n")/2;
        uint8_t *data=av_mallocz(FFMAX(bytes,(limit+7)/8)+AV_INPUT_BUFFER_PADDING_SIZE);
        for (int i=0;i<bytes;i++) { unsigned v;if (sscanf(hex+2*i,"%2x",&v)!=1) return 2;data[i]=v; }
        GetBitContext gb;init_get_bits(&gb,data,limit);skip_bits_long(&gb,start);
        IndividualChannelStream ics;memset(&ics,0x51,sizeof(ics));
        ics.window_sequence[0]=original_seq;ics.window_sequence[1]=1;
        ics.use_kb_window[0]=1;ics.use_kb_window[1]=0;
        ics.num_window_groups=prev;ics.num_swb=7;ics.swb_offset=ff_swb_offset_128[8];
        ics.predictor_present=pred;
        active->oc[1].m4ac.object_type=aot;active->oc[1].m4ac.sampling_index=rate;
        active->oc[1].m4ac.frame_length_short=short_frame;
        active->avctx->err_recognition=strict?AV_EF_BITSTREAM:0;active->is_fixed=fixed;
        channel=&ics;wire=&gb;event_count=0;mutation=mode;
        int ret=decode_ics_info(active,&ics,&gb);uint32_t h[ICS_WORDS];
        channel_words(&ics,rate,h);
        word(ret);word(get_bits_count(&gb));word(event_count);
        word(active->avctx->err_recognition);word(active->oc[1].m4ac.object_type);
        word(active->oc[1].m4ac.sampling_index);word(active->oc[1].m4ac.frame_length_short);
        for (int i=0;i<ICS_WORDS;i++) word(h[i]);
        for (int j=0;j<event_count;j++) for (int i=0;i<3+ICS_WORDS;i++) word(events[j][i]);
        av_free(data);
    }
    avcodec_free_context(&active->avctx);av_free(active);return ferror(stdout)!=0;
}
