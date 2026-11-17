/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PROCESS_CONTROL_H
#define VIVE_FFMPEG_PROCESS_CONTROL_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VV_RESULT_TYPE_vive_ffmpeg_interrupt_requested
#define VV_RESULT_TYPE_vive_ffmpeg_interrupt_requested
struct vive_ffmpeg_interrupt_requested_result {
  bool ok;
  uint64_t out_interrupt;
};
#endif
#ifndef VV_RESULT_TYPE_vive_ffmpeg_signal_forces_exit
#define VV_RESULT_TYPE_vive_ffmpeg_signal_forces_exit
struct vive_ffmpeg_signal_forces_exit_result {
  bool ok;
  uint64_t out_hard;
};
#endif

struct vive_ffmpeg_interrupt_requested_result vive_ffmpeg_interrupt_requested(uint64_t x0, uint64_t x1);
struct vive_ffmpeg_signal_forces_exit_result vive_ffmpeg_signal_forces_exit(uint64_t x0);
bool vive_ffmpeg_console_event(uint64_t x0, uint64_t *result);
bool vive_ffmpeg_terminal_init(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool vive_ffmpeg_read_key(uint64_t x0, uint64_t *result);
bool vive_ffmpeg_benchmark_sample(uint64_t x0, uint64_t x1, uint64_t x2);

bool ffpc_apply_tty(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ffpc_console_log(uint64_t, uint64_t);
bool ffpc_deliver(uint64_t);
bool ffpc_exited(uint64_t *);
bool ffpc_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffpc_get_handle(uint64_t *, uint64_t *);
bool ffpc_get_tty(uint64_t, uint64_t *);
bool ffpc_getch(uint64_t *);
bool ffpc_install(uint64_t, uint64_t);
bool ffpc_kbhit(uint64_t *);
bool ffpc_mask(uint64_t);
bool ffpc_origin(uint64_t *, uint64_t *);
bool ffpc_pipe_bytes(uint64_t, uint64_t *, uint64_t *);
bool ffpc_raw_masks(uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffpc_read_byte(uint64_t *, uint64_t *);
bool ffpc_sample(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffpc_sample_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffpc_save_sample(uint64_t);
bool ffpc_save_tty(uint64_t);
bool ffpc_select(uint64_t *);
bool ffpc_yield(void);

#endif
