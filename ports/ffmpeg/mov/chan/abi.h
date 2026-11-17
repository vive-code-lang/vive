/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_QT_CHAN_ABI_H
#define VIVE_QT_CHAN_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_qt_chan_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_qt_chan_write(uint64_t, uint64_t);
bool ff_vive_qt_chan_be(uint64_t, uint64_t *);
bool ff_vive_qt_chan_le(uint64_t, uint64_t *);
bool ff_vive_qt_chan_eof(uint64_t, uint64_t *);
bool ff_vive_qt_chan_skip(uint64_t, uint64_t);
bool ff_vive_qt_chan_count(uint64_t, uint64_t *);
bool ff_vive_qt_chan_set_count(uint64_t, uint64_t);
bool ff_vive_qt_chan_uninit(uint64_t);
bool ff_vive_qt_chan_custom(uint64_t, uint64_t, uint64_t *);
bool ff_vive_qt_chan_id(uint64_t, uint64_t, uint64_t);
bool ff_vive_qt_chan_from_mask(uint64_t, uint64_t);
bool ff_vive_qt_chan_retype(uint64_t, uint64_t *);
bool ff_vive_qt_chan_diagnostic(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qt_chan_put32(uint64_t, uint64_t);
bool vive_qt_chan_choose(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_qt_chan_atom(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_qt_choice_channel(uint64_t, uint64_t, uint64_t *);
bool ff_vive_qt_choice_outputs(uint64_t, uint64_t, uint64_t);
bool ff_vive_qt_choice_alloc(uint64_t, uint64_t *);
bool ff_vive_qt_choice_store(uint64_t, uint64_t, uint64_t);
bool ff_vive_qt_choice_free(uint64_t);
bool ff_vive_qt_choice_publish(uint64_t);
bool ff_vive_qt_emit_tell(uint64_t, uint64_t *);
bool ff_vive_qt_emit_choose(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_qt_emit_warning(uint64_t);
bool ff_vive_qt_emit_single(uint64_t, uint64_t *);
bool ff_vive_qt_emit_set(uint64_t, uint64_t, uint64_t);
bool ff_vive_qt_emit_label(uint64_t, uint64_t, uint64_t *);
bool ff_vive_qt_emit_channels(uint64_t, uint64_t *);
bool ff_vive_qt_emit_put32(uint64_t, uint64_t);
bool ff_vive_qt_emit_free(uint64_t);
bool ff_vive_qt_emit_seek(uint64_t, uint64_t);
#endif
