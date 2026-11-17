/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveMuxUnescape {
    char **pdst;
    size_t *dst_len;
    const char **pstr;
    char delim;
    const char *str;
    char *dst;
    size_t len;
    size_t idx;
} ViveMuxUnescape;

typedef struct ViveMuxEncStatsInit {
    OutputStream *ost;
    EncStats *es;
    int pre;
    const char *path;
    const char *fmt_spec;
    const char *next;
    int ret;
    EncStatsComponent *c;
    char *val;
    size_t val_len;
    size_t i;
} ViveMuxEncStatsInit;

typedef struct ViveMuxEncStatsGetFile {
    AVIOContext **io;
    const char *path;
    struct EncStatsFile *esf;
    int ret;
    int i;
} ViveMuxEncStatsGetFile;

typedef struct ViveMuxOfEncStatsClose {
    int i;
} ViveMuxOfEncStatsClose;
