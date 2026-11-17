/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveMuxCheckOptBitexact {
    void *ctx;
    const AVDictionary *opts;
    const char *opt_name;
    int flag;
    const AVDictionaryEntry *e;
    const AVOption *o;
    int val;
} ViveMuxCheckOptBitexact;

typedef struct ViveMuxGetLine {
    AVIOContext *s;
    AVBPrint *bprint;
    char c;
} ViveMuxGetLine;

typedef struct ViveMuxGetPresetFile2 {
    const char *preset_name;
    const char *codec_name;
    AVIOContext **s;
    int i;
    int ret;
    char filename[1000];
    char *env_avconv_datadir;
    char *env_home;
    const char *base[3];
} ViveMuxGetPresetFile2;

typedef struct ViveMuxMuxStreamAlloc {
    Muxer *mux;
    enum AVMediaType type;
    const char *type_str;
    MuxStream *ms;
} ViveMuxMuxStreamAlloc;

typedef struct ViveMuxMuxAlloc {
    Muxer *mux;
} ViveMuxMuxAlloc;
