/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveMuxParseForcedKeyFrames {
    void *log;
    KeyframeForceCtx *kf;
    const Muxer *mux;
    const char *spec;
    const char *p;
    int n;
    int i;
    int ret;
    int size;
    int index;
    int64_t t;
    int64_t *pts;
    char *next;
    AVChapter * const *ch;
    unsigned int nb_ch;
    int j;
    const AVChapter *c;
} ViveMuxParseForcedKeyFrames;

typedef struct ViveMuxProcessForcedKeyframes {
    Muxer *mux;
    const OptionsContext *o;
    int i;
    OutputStream *ost;
    const char *forced_keyframes;
    int ret;
    int ret_2;
} ViveMuxProcessForcedKeyframes;
