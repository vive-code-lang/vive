/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct PrompegContext {
    const AVClass *class;
    URLContext *peer[2];
    int ttl, l, d;
    uint8_t *state;
    size_t state_size;
    int packet_size;
} PrompegContext;
