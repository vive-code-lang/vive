/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int mxfi_prores(AVFormatContext *s, AVStream *st, AVPacket *pkt);
static int mxfi_dnxhd(AVFormatContext *s, AVStream *st, AVPacket *pkt);
static int mxfi_dv(AVFormatContext *s, AVStream *st, AVPacket *pkt);
static int mxfi_ffv1(AVFormatContext *s, AVStream *st, AVPacket *pkt);
static int mxfi_jpeg2000(AVFormatContext *s, AVStream *st, AVPacket *pkt);
static int mxfi_h264(AVFormatContext *s, AVStream *st,
                                AVPacket *pkt, MXFIndexEntry *e);
static int mxfi_mpeg2(AVFormatContext *s, AVStream *st,
                                 AVPacket *pkt, MXFIndexEntry *e);
