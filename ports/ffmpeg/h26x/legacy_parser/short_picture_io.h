/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "short_picture_call.h"

bool ff_vive_short_parser_save(uint64_t call, uint64_t state, uint64_t found)
{
    ParseContext *pc = ((FFViveShortPicture *)(uintptr_t)call)->pc;
    pc->state = state;
    pc->frame_start_found = found;
    return true;
}

bool ff_vive_short_parser_combine(uint64_t call, uint64_t next, uint64_t *status, uint64_t *length)
{
    FFViveShortPicture *p = (FFViveShortPicture *)(uintptr_t)call;
    *status = (uint32_t)ff_combine_frame(p->pc, (int32_t)next, &p->data, &p->size);
    *length = p->size;
    return true;
}

bool ff_vive_short_parser_publish(uint64_t call, uint64_t present)
{
    FFViveShortPicture *p = (FFViveShortPicture *)(uintptr_t)call;
    *p->output = present ? p->data : NULL;
    *p->output_size = present ? p->size : 0;
    return true;
}
