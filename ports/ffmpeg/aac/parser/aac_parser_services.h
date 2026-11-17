/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdint.h>
#include "aac_parser_frame.h"

bool ff_vive_parser_combine(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_parser_publish(uint64_t);

bool ff_vive_parser_combine(uint64_t job, uint64_t next, uint64_t *status, uint64_t *count)
{
    ViveParserFrame *f = (ViveParserFrame *)(uintptr_t)job;
    *status = (uint64_t)(int64_t)ff_combine_frame(f->parser->priv_data, (int)next, &f->data, &f->size);
    *count = f->size;
    return true;
}

bool ff_vive_parser_publish(uint64_t job)
{
    ViveParserFrame *f = (ViveParserFrame *)(uintptr_t)job;
    *f->output = f->data;
    *f->output_size = f->size;
    return true;
}
