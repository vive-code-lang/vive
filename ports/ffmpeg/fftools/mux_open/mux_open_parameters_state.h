/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveMuxOstGetFilters {
    const OptionsContext *o;
    AVFormatContext *oc;
    OutputStream *ost;
    char **dst;
    const char *filters;
    const char *filters_script;
} ViveMuxOstGetFilters;

typedef struct ViveMuxNewStreamAudio {
    Muxer *mux;
    const OptionsContext *o;
    OutputStream *ost;
    MuxStream *ms;
    AVFormatContext *oc;
    AVStream *st;
    AVCodecContext *audio_enc;
    int channels;
    const char *layout;
    const char *sample_fmt;
} ViveMuxNewStreamAudio;

typedef struct ViveMuxNewStreamSubtitle {
    Muxer *mux;
    const OptionsContext *o;
    OutputStream *ost;
    AVStream *st;
    AVCodecContext *subtitle_enc;
    AVCodecDescriptor const *input_descriptor;
    AVCodecDescriptor const *output_descriptor;
    int input_props;
    int output_props;
    const char *frame_size;
    int ret;
} ViveMuxNewStreamSubtitle;

typedef struct ViveMuxOstBindFilter {
    const Muxer *mux;
    MuxStream *ms;
    OutputFilter *ofilter;
    const OptionsContext *o;
    AVRational enc_tb;
    enum VideoSyncMethod vsync_method;
    int keep_pix_fmt;
    int autoscale;
    int threads_manual;
    const ViewSpecifier *vs;
    SchedulerNode *src;
    OutputStream *ost;
    AVCodecContext *enc_ctx;
    char name[16];
    char *filters;
    int ret;
    OutputFilterOptions opts;
} ViveMuxOstBindFilter;

typedef struct ViveMuxStreamcopyInit {
    const OptionsContext *o;
    const Muxer *mux;
    OutputStream *ost;
    AVDictionary **encoder_opts;
    MuxStream *ms;
    const InputStream *ist;
    const InputFile *ifile;
    AVCodecParameters *par;
    uint32_t codec_tag;
    AVCodecContext *codec_ctx;
    AVRational fr;
    int ret;
    const char *filters;
    const char *filters_script;
    const struct AVCodecTag * const *ct;
    unsigned int codec_tag_tmp;
    int i;
    const AVPacketSideData *sd_src;
    AVPacketSideData *sd_dst;
    AVRational sar;
} ViveMuxStreamcopyInit;
