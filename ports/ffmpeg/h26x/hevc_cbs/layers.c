/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_sei.h"

static void describe(const CodedBitstreamFragment *f, const AVBufferRef *input)
{
    printf("units %d", f->nb_units);
    for (int i = 0; i < f->nb_units; i++) {
        const CodedBitstreamUnit *u = &f->units[i];
        printf(" %u,%d,%d", u->type, !!u->content, u->data_ref && u->data_ref->buffer == input->buffer);
    }
    putchar('\n');
}

int main(void)
{
    static const uint8_t bytes[] = {
        0,0,1, 0x46,1,0x10,       /* decoded base-layer AUD */
        0,0,1, 0x4e,9,0xab,0x80,  /* opaque enhancement prefix SEI */
        0,0,1, 0x02,9,0xdd,0x80,  /* opaque enhancement VCL */
        0,0,1, 0x50,9,0xcd,0x80,  /* opaque enhancement suffix SEI */
    };
    CodedBitstreamContext *c = NULL;
    CodedBitstreamFragment frag = {0};
    AVBufferRef *input = av_buffer_allocz(sizeof(bytes) + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!input || ff_cbs_init(&c, AV_CODEC_ID_HEVC, NULL) < 0) return 1;
    memcpy(input->data, bytes, sizeof(bytes));
    if (ff_cbs_read(c, &frag, input, input->data, sizeof(bytes)) < 0) return 2;
    describe(&frag, input);
    /* Opaque SEI units can coexist with a new, editable base-layer message. */
    SEIRawAlternativeTransferCharacteristics transfer = { .preferred_transfer_characteristics = 16 };
    SEIRawMessage *found = NULL;
    unsigned type = SEI_TYPE_ALTERNATIVE_TRANSFER_CHARACTERISTICS;
    if (ff_cbs_sei_find_message(c, &frag, type, &found) >= 0) return 3;
    if (ff_cbs_sei_add_message(c, &frag, 1, type, &transfer, NULL) < 0) return 4;
    found = NULL;
    if (ff_cbs_sei_find_message(c, &frag, type, &found) < 0 || found->payload != &transfer) return 5;
    ff_cbs_sei_delete_message_type(c, &frag, type);
    describe(&frag, input);
    ff_cbs_fragment_free(&frag);
    int count = av_buffer_get_ref_count(input);
    printf("references after free %d\n", count);
    av_buffer_unref(&input);
    ff_cbs_close(&c);
    return count != 1;
}
