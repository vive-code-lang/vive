/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_V4CTRL_H
#define VIVE_V4CTRL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vctrl_alloc(uint64_t, uint64_t *);
bool ff_vctrl_append(uint64_t, uint64_t *);
bool ff_vctrl_caps(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vctrl_card(uint64_t, uint64_t, uint64_t *);
bool ff_vctrl_channel(uint64_t, uint64_t, uint64_t *);
bool ff_vctrl_close_fd(uint64_t, uint64_t);
bool ff_vctrl_closedir(uint64_t);
bool ff_vctrl_config(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vctrl_connect(uint64_t, uint64_t *);
bool ff_vctrl_default_dimensions(uint64_t, uint64_t *);
bool ff_vctrl_describe(uint64_t, uint64_t *);
bool ff_vctrl_descriptor(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vctrl_device_path(uint64_t, uint64_t *);
bool ff_vctrl_display(uint64_t, uint64_t, uint64_t);
bool ff_vctrl_driver(uint64_t, uint64_t *);
bool ff_vctrl_format(uint64_t, uint64_t *, uint64_t *);
bool ff_vctrl_frame_shape(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vctrl_free(uint64_t);
bool ff_vctrl_identified(uint64_t, uint64_t *);
bool ff_vctrl_input(uint64_t, uint64_t *);
bool ff_vctrl_list_close(uint64_t, uint64_t);
bool ff_vctrl_list_device(uint64_t, uint64_t *);
bool ff_vctrl_make_pool(uint64_t, uint64_t *);
bool ff_vctrl_next_name(uint64_t, uint64_t *, uint64_t *);
bool ff_vctrl_open(uint64_t, uint64_t, uint64_t *);
bool ff_vctrl_opendir(uint64_t, uint64_t *);
bool ff_vctrl_option_pixel(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vctrl_preferred(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vctrl_queue_type(uint64_t, uint64_t);
bool ff_vctrl_ready(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vctrl_setup(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vctrl_start(uint64_t, uint64_t *);
bool ff_vctrl_stream(uint64_t, uint64_t *);
bool ff_vctrl_timing(uint64_t, uint64_t *);
bool ff_vctrl_try_format(uint64_t, uint64_t, uint64_t *);
bool vive_v4ctrl_dev_name(const uint8_t *p0, size_t n0, uint64_t *result);
bool vive_v4ctrl_device(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_v4ctrl_header(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_v4ctrl_list(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_v4ctrl_negotiate(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_v4ctrl_probe(const uint8_t *p0, size_t n0, uint64_t *result);
#endif
