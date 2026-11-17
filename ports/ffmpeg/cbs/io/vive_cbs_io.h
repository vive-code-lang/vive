/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_IO_H
#define VIVE_CBS_IO_H
#include "cbs_instance.h"

#define CBS_IO_CODEC VIVE_CBS_HOST(io_codec)
bool CBS_IO_CODEC(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#define CBS_IO_NEW_CONTEXT VIVE_CBS_HOST(io_new_context)
bool CBS_IO_NEW_CONTEXT(uint64_t);
#define CBS_IO_NEW_PRIVATE VIVE_CBS_HOST(io_new_private)
bool CBS_IO_NEW_PRIVATE(uint64_t, uint64_t);
#define CBS_IO_DEFAULTS VIVE_CBS_HOST(io_defaults)
bool CBS_IO_DEFAULTS(uint64_t);
#define CBS_IO_PUBLISH_CONTEXT VIVE_CBS_HOST(io_publish_context)
bool CBS_IO_PUBLISH_CONTEXT(uint64_t);
#define CBS_IO_DROP_CONTEXT VIVE_CBS_HOST(io_drop_context)
bool CBS_IO_DROP_CONTEXT(uint64_t);
#define CBS_IO_FLUSH_HOOK VIVE_CBS_HOST(io_flush_hook)
bool CBS_IO_FLUSH_HOOK(uint64_t);
#define CBS_IO_CLOSE_HOOK VIVE_CBS_HOST(io_close_hook)
bool CBS_IO_CLOSE_HOOK(uint64_t);
#define CBS_IO_DROP_WRITER VIVE_CBS_HOST(io_drop_writer)
bool CBS_IO_DROP_WRITER(uint64_t);
#define CBS_IO_HAS_OPTIONS VIVE_CBS_HOST(io_has_options)
bool CBS_IO_HAS_OPTIONS(uint64_t, uint64_t *);
#define CBS_IO_DROP_OPTIONS VIVE_CBS_HOST(io_drop_options)
bool CBS_IO_DROP_OPTIONS(uint64_t);
#define CBS_IO_DROP_PRIVATE VIVE_CBS_HOST(io_drop_private)
bool CBS_IO_DROP_PRIVATE(uint64_t);

#define CBS_IO_BORROW_INPUT VIVE_CBS_HOST(io_borrow_input)
bool CBS_IO_BORROW_INPUT(uint64_t);
#define CBS_IO_COPY_INPUT VIVE_CBS_HOST(io_copy_input)
bool CBS_IO_COPY_INPUT(uint64_t, uint64_t);
#define CBS_IO_SPLIT VIVE_CBS_HOST(io_split)
bool CBS_IO_SPLIT(uint64_t, uint64_t, uint64_t *);
#define CBS_IO_NEXT_INPUT VIVE_CBS_HOST(io_next_input)
bool CBS_IO_NEXT_INPUT(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#define CBS_IO_SELECTION VIVE_CBS_HOST(io_selection)
bool CBS_IO_SELECTION(uint64_t, uint64_t, uint64_t *);
#define CBS_IO_RELEASE_CONTENT VIVE_CBS_HOST(io_release_content)
bool CBS_IO_RELEASE_CONTENT(uint64_t);
#define CBS_IO_DECODE VIVE_CBS_HOST(io_decode)
bool CBS_IO_DECODE(uint64_t, uint64_t *);
#define CBS_IO_UNIMPLEMENTED VIVE_CBS_HOST(io_unimplemented)
bool CBS_IO_UNIMPLEMENTED(uint64_t, uint64_t);
#define CBS_IO_SKIPPED VIVE_CBS_HOST(io_skipped)
bool CBS_IO_SKIPPED(uint64_t, uint64_t);
#define CBS_IO_READ_ERROR VIVE_CBS_HOST(io_read_error)
bool CBS_IO_READ_ERROR(uint64_t, uint64_t, uint64_t);

#define CBS_IO_NEXT_OUTPUT VIVE_CBS_HOST(io_next_output)
bool CBS_IO_NEXT_OUTPUT(uint64_t, uint64_t, uint64_t *, uint64_t *);
#define CBS_IO_RELEASE_UNIT_DATA VIVE_CBS_HOST(io_release_unit_data)
bool CBS_IO_RELEASE_UNIT_DATA(uint64_t);
#define CBS_IO_WRITER VIVE_CBS_HOST(io_writer)
bool CBS_IO_WRITER(uint64_t, uint64_t *, uint64_t *);
#define CBS_IO_RESERVE VIVE_CBS_HOST(io_reserve)
bool CBS_IO_RESERVE(uint64_t, uint64_t, uint64_t *);
#define CBS_IO_ENCODE VIVE_CBS_HOST(io_encode)
bool CBS_IO_ENCODE(uint64_t, uint64_t *);
#define CBS_IO_BIT_COUNT VIVE_CBS_HOST(io_bit_count)
bool CBS_IO_BIT_COUNT(uint64_t, uint64_t *);
#define CBS_IO_FLUSH_BITS VIVE_CBS_HOST(io_flush_bits)
bool CBS_IO_FLUSH_BITS(uint64_t, uint64_t, uint64_t *);
#define CBS_IO_SAVE_UNIT VIVE_CBS_HOST(io_save_unit)
bool CBS_IO_SAVE_UNIT(uint64_t, uint64_t, uint64_t);
#define CBS_IO_WRITE_ERROR VIVE_CBS_HOST(io_write_error)
bool CBS_IO_WRITE_ERROR(uint64_t, uint64_t);
#define CBS_IO_RELEASE_FRAGMENT VIVE_CBS_HOST(io_release_fragment)
bool CBS_IO_RELEASE_FRAGMENT(uint64_t);
#define CBS_IO_ASSEMBLE VIVE_CBS_HOST(io_assemble)
bool CBS_IO_ASSEMBLE(uint64_t, uint64_t *, uint64_t *);
#define CBS_IO_CLEAR_EXTRA VIVE_CBS_HOST(io_clear_extra)
bool CBS_IO_CLEAR_EXTRA(uint64_t);
#define CBS_IO_SAVE_EXTRA VIVE_CBS_HOST(io_save_extra)
bool CBS_IO_SAVE_EXTRA(uint64_t, uint64_t, uint64_t);
#define CBS_IO_PUBLISH_PACKET VIVE_CBS_HOST(io_publish_packet)
bool CBS_IO_PUBLISH_PACKET(uint64_t);

bool VIVE_CBS_ROOT(io_close)(uint64_t, uint64_t, uint64_t);
bool VIVE_CBS_ROOT(io_flush)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(io_open)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(io_read)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(io_write)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(io_copy_padded)(const uint8_t *, size_t, uint8_t *, size_t);
#endif
