/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MOV_READER_H
#define VIVE_MOV_READER_H
#include "mov.h"
#define MOV_TAG(a,b,c,d) ((uint32_t)(a)<<24|(uint32_t)(b)<<16|(uint32_t)(c)<<8|(uint32_t)(d))
enum { MOV_MAX_PACKETS=4194304 };
struct MovBox { uint32_t tag; struct MovView data; };
bool mov_next(struct MovView,size_t *,struct MovBox *);
bool mov_field(struct MovView,size_t,uint32_t *);
bool mov_add(struct MovFile *,struct MovPacket);
const char *mov_movie(struct MovFile *);
const char *mov_fragment(struct MovFile *,struct MovView,uint64_t);
#endif
