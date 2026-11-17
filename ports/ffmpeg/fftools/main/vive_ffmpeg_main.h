/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MAIN_H
#define VIVE_FFMPEG_MAIN_H
#include <stdbool.h>
#include <stdint.h>
bool vive_ffmpeg_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffm_boot(uint64_t);
bool ffm_allocate(uint64_t *);
bool ffm_release(uint64_t);
bool ffm_parse(uint64_t, uint64_t, uint64_t *);
bool ffm_files(uint64_t *, uint64_t *);
bool ffm_missing(uint64_t);
bool ffm_begin_benchmark(uint64_t);
bool ffm_benchmarking(uint64_t *);
bool ffm_end_benchmark(uint64_t);
bool ffm_announce(void);
bool ffm_start(uint64_t, uint64_t *);
bool ffm_interactive(uint64_t *);
bool ffm_prompt(void);
bool ffm_clock(uint64_t *);
bool ffm_wait(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffm_signals(uint64_t *);
bool ffm_keyboard(uint64_t, uint64_t *);
bool ffm_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffm_stop(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffm_trailer(uint64_t, uint64_t *);
bool ffm_terminal(void);
bool ffm_cleanup(uint64_t);
bool ffm_exiting(uint64_t);
#endif
