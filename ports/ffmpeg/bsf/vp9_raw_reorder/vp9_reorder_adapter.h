/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_REORDER_ADAPTER_H
#define VIVE_VP9_REORDER_ADAPTER_H
#ifdef VIVE_VP9_REORDER_LOCAL
#include VIVE_VP9_REORDER_LOCAL
#else
#include "vp9_reorder_vive.h"
#include "value-results/vive_vp9_reorder_input.h"
#include "value-results/vive_vp9_reorder_header.h"
#include "value-results/vive_vp9_reorder_emit.h"
#include "value-results/vive_vp9_reorder_next.h"
#endif
enum { VP9_REORDER_EMPTY = 1, VP9_REORDER_SUPERFRAME };
enum { VP9_REORDER_BAD_MARKER = 1, VP9_REORDER_BAD_PROFILE, VP9_REORDER_BAD_SYNC };
enum { VP9_REORDER_TOGETHER = 1, VP9_REORDER_DECODE, VP9_REORDER_SHOW, VP9_REORDER_MISSING };
#endif
