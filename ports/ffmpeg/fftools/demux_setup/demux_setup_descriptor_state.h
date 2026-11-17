/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveDemuxIstAdd {
    const OptionsContext *o;
    Demuxer *d;
    AVStream *st;
    AVDictionary **opts_used;
    AVFormatContext *ic;
    AVCodecParameters *par;
    DemuxStream *ds;
    InputStream *ist;
    const char *framerate;
    const char *hwaccel_device;
    const char *hwaccel;
    const char *apply_cropping;
    const char *hwaccel_output_format;
    const char *codec_tag;
    const char *bsfs;
    char *next;
    const char *discard_str;
    int ret;
    const AVClass *pclass;
    uint32_t tag;
    uint8_t buf[4];
    enum AVHWDeviceType type;
    char buf_2[32];
    const char *ch_layout_str;
    AVChannelLayout ch_layout;
    int guess_layout_max;
    const char *canvas_size;
} ViveDemuxIstAdd;

typedef struct ViveDemuxDemuxStreamAlloc {
    Demuxer *d;
    AVStream *st;
    const char *type_str;
    InputFile *f;
    DemuxStream *ds;
} ViveDemuxDemuxStreamAlloc;

typedef struct ViveDemuxDemuxAlloc {
    Demuxer *d;
} ViveDemuxDemuxAlloc;
