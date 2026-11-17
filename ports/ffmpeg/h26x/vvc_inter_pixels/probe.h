/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VVC_INTER_PIXELS_PROBE_H
#define VVC_INTER_PIXELS_PROBE_H
#include <stddef.h>
#include <stdint.h>
#include "libavcodec/vvc/dsp.h"
void vvci_observe(const char *family, const void *bytes, size_t length);
void vvci_probe_dmvr(const VVCInterDSPContext *inter, int depth);
void vvci_probe_flow(const VVCInterDSPContext *inter, int depth);
#endif
