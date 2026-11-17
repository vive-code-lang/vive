/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_MDCT_CONTEXT_H
#define VIVE_TX_MDCT_CONTEXT_H

typedef struct ViveMdctSetup {
    AVTXContext *ctx;
    const void *scale;
} ViveMdctSetup;
#endif
