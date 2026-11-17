/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AU_ABI_H
#define VIVE_FFMPEG_AU_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_au_probe(const uint8_t *, size_t, uint64_t *);
bool vive_au_read_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_au_write_header(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_au_write_trailer(uint64_t);
bool ff_vive_au_get32(uint64_t, uint64_t *);
bool ff_vive_au_get8(uint64_t, uint64_t *);
bool ff_vive_au_input_end(uint64_t, uint64_t *);
bool ff_vive_au_note_start(uint64_t, uint64_t, uint64_t);
bool ff_vive_au_note_chars(uint64_t, uint64_t, uint64_t);
bool ff_vive_au_note_finish(uint64_t, uint64_t, uint64_t *);
bool ff_vive_au_note_close(uint64_t);
bool ff_vive_au_note_free(uint64_t);
bool ff_vive_au_note_matches(uint64_t, uint64_t, uint64_t *);
bool ff_vive_au_note_store(uint64_t, uint64_t);
bool ff_vive_au_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_au_codec_bits(uint64_t, uint64_t *);
bool ff_vive_au_new_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *);
bool ff_vive_au_output_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_au_output_tag(uint64_t, uint64_t);
bool ff_vive_au_note_entry(uint64_t, uint64_t, uint64_t *);
bool ff_vive_au_note_pair(uint64_t, uint64_t);
bool ff_vive_au_note_size(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_au_save_header(uint64_t, uint64_t);
bool ff_vive_au_put32(uint64_t, uint64_t);
bool ff_vive_au_put_note(uint64_t, uint64_t);
bool ff_vive_au_position(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_au_seek(uint64_t, uint64_t);
#endif
