/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Include only while compiling the two ownership-test copies of utils.c. */
#include "libavutil/mem.h"
void *swv_fault_malloc(size_t);
void swv_fault_free(void *);
void swv_fault_freep(void *);
#define av_malloc swv_fault_malloc
#define av_free swv_fault_free
#define av_freep swv_fault_freep
