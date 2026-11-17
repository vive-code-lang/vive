/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveMuxPixFmtParse {
    OutputStream *ost;
    const char *name;
    const enum AVPixelFormat *fmts;
    enum AVPixelFormat fmt;
    int ret;
    const char *name_canonical;
    int len;
    char name_other[64];
    enum AVPixelFormat fmt_other;
} ViveMuxPixFmtParse;
