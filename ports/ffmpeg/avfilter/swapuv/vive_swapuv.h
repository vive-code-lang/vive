/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWAPUV_H
#define VIVE_SWAPUV_H
#include <stdbool.h>
#include <stdint.h>

bool vive_swapuv_format(uint64_t flags,uint64_t allowed,uint64_t count,uint64_t u_depth,uint64_t v_depth,uint64_t *accepted);
bool vive_swapuv_query(uint64_t job,uint64_t allowed,uint64_t *status);
bool vive_swapuv_buffer(uint64_t link,uint64_t w,uint64_t h,uint64_t *output);
bool vive_swapuv_frame(uint64_t link,uint64_t raw,uint64_t invalid,uint64_t *status);

bool ff_vive_swapuv_desc(uint64_t fmt,uint64_t *desc,uint64_t *flags,uint64_t *count,uint64_t *u,uint64_t *v);
bool ff_vive_swapuv_component(uint64_t desc,uint64_t i,uint64_t *off,uint64_t *shift,uint64_t *plane);
bool ff_vive_swapuv_append(uint64_t job,uint64_t fmt,uint64_t *code);
bool ff_vive_swapuv_formats(uint64_t job,uint64_t *code);
bool ff_vive_swapuv_allocate(uint64_t link,uint64_t w,uint64_t h,uint64_t *raw);
bool ff_vive_swapuv_read_pair(uint64_t raw,uint64_t left,uint64_t right,uint64_t *a,uint64_t *sa,uint64_t *ba,uint64_t *b,uint64_t *sb,uint64_t *bb);
bool ff_vive_swapuv_write_pair(uint64_t raw,uint64_t left,uint64_t right,uint64_t a,uint64_t sa,uint64_t ba,uint64_t b,uint64_t sb,uint64_t bb);
bool ff_vive_swapuv_free(uint64_t raw);
bool ff_vive_swapuv_send(uint64_t link,uint64_t raw,uint64_t *status);
#endif
