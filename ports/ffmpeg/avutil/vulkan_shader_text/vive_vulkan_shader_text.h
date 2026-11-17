/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VULKAN_SHADER_TEXT_H
#define VIVE_VULKAN_SHADER_TEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vkst_common(uint64_t);
bool ff_vkst_assume(uint64_t);
bool ff_vkst_noassume(uint64_t);
bool ff_vkst_debug(uint64_t);
bool ff_vkst_mesh(uint64_t);
bool ff_vkst_newline(uint64_t);
bool ff_vkst_comment(uint64_t, uint64_t);
bool ff_vkst_subgroup(uint64_t, uint64_t);
bool ff_vkst_extension(uint64_t, uint64_t);
bool ff_vkst_workgroup(uint64_t);
bool ff_vkst_line(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkst_stage(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkst_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkst_print_lines(uint64_t, const uint8_t *, size_t);
bool ff_vkst_set_info(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkst_begin(uint64_t, uint64_t);
bool ff_vkst_binding(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkst_write_binding(uint64_t, uint64_t, uint64_t);
bool ff_vkst_pool_count(uint64_t, uint64_t *);
bool ff_vkst_pool_type(uint64_t, uint64_t, uint64_t *);
bool ff_vkst_new_type(uint64_t, uint64_t, uint64_t);
bool ff_vkst_add_count(uint64_t, uint64_t, uint64_t);
bool ff_vkst_finish(uint64_t, uint64_t, uint64_t);
bool ff_vkst_label(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkst_length(uint64_t, uint64_t *);
bool ff_vkst_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vkst_layout_begin(uint64_t, uint64_t, uint64_t);
bool ff_vkst_dimension(uint64_t, uint64_t);
bool ff_vkst_index(uint64_t, uint64_t);
bool ff_vkst_string(uint64_t, uint64_t);
bool ff_vkst_close(uint64_t);
bool ff_vkst_comma(uint64_t);
bool ff_vkst_uniform(uint64_t);
bool ff_vkst_space(uint64_t);
bool ff_vkst_unsigned(uint64_t);
bool ff_vkst_signed(uint64_t);
bool ff_vkst_open_block(uint64_t);
bool ff_vkst_close_block(uint64_t);
bool ff_vkst_semicolon(uint64_t);
bool ff_vkst_line_end(uint64_t);
bool vive_vkst_descriptors(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
