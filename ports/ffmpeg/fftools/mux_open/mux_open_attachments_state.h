/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveMuxOfAddAttachments {
    Muxer *mux;
    const OptionsContext *o;
    MuxStream *ms;
    OutputStream *ost;
    int err;
    int i;
    AVIOContext *pb;
    uint8_t *attachment;
    char *attachment_filename;
    const char *p;
    int64_t len;
} ViveMuxOfAddAttachments;
