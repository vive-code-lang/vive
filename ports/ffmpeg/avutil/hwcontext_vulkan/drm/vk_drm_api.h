/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_DRM_API_H
#define VIVE_VK_DRM_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkdrm_counts(uint64_t, uint64_t *, uint64_t *);
bool ff_vkdrm_table(uint64_t *);
bool ff_vkdrm_row(uint64_t, uint64_t *, uint64_t *);
bool ff_vkdrm_layer(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkdrm_failure(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_frame_alloc(uint64_t, uint64_t *);
bool ff_vkdrm_image_query(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_layout_in(uint64_t, uint64_t, uint64_t);
bool ff_vkdrm_image_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_sem_timeline(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_image_state(uint64_t, uint64_t);
bool ff_vkdrm_dup_object(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_fd_properties(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_requirements(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkdrm_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_mem_size(uint64_t, uint64_t);
bool ff_vkdrm_close_fd(uint64_t);
bool ff_vkdrm_binding(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkdrm_bind_images(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_free_frame(uint64_t);
bool ff_vkdrm_import_mapped(uint64_t);
bool ff_vkdrm_create_map(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_abort_map(uint64_t);
bool ff_vkdrm_map_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkdrm_imported_sync(uint64_t, uint64_t *);
bool ff_vkdrm_mapped(uint64_t, uint64_t);
bool vive_vkdrm_import_frame(uint64_t, uint64_t *);
bool ff_vkdrm_sync_info(uint64_t, uint64_t *, uint64_t *);
bool ff_vkdrm_implicit_fd(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkdrm_binary_sem(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_import_sem(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_destroy_sem(uint64_t, uint64_t);
bool ff_vkdrm_exec_start(uint64_t);
bool ff_vkdrm_exec_sems(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_exec_frame(uint64_t, uint64_t *);
bool ff_vkdrm_barrier(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkdrm_submit(uint64_t, uint64_t *);
bool ff_vkdrm_prepare_import(uint64_t, uint64_t *);
bool vive_vkdrm_sync_frame(uint64_t, uint64_t *);
bool ff_vkdrm_desc_alloc(uint64_t, uint64_t *);
bool ff_vkdrm_prepare_export(uint64_t, uint64_t *);
bool ff_vkdrm_wait_timelines(uint64_t, uint64_t);
bool ff_vkdrm_modifier(uint64_t, uint64_t *);
bool ff_vkdrm_image_count(uint64_t, uint64_t *);
bool ff_vkdrm_has_memory(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_export_fd(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_object_out(uint64_t, uint64_t);
bool ff_vkdrm_set_layers(uint64_t, uint64_t);
bool ff_vkdrm_layer_out_info(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkdrm_set_layer(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkdrm_plane_out(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkdrm_export_mapped(uint64_t);
bool ff_vkdrm_desc_free(uint64_t);
bool ff_vkdrm_resync(uint64_t);
bool ff_vkdrm_object_fd(uint64_t, uint64_t, uint64_t *);
bool vive_vkdrm_export_frame(uint64_t, uint64_t *);
bool vive_vkdrm_unmap(uint64_t);
bool ff_vkdrm_temp_alloc(uint64_t, uint64_t *);
bool ff_vkdrm_temp_format(uint64_t);
bool ff_vkdrm_va_wait(uint64_t);
bool ff_vkdrm_map_temp(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_map_external(uint64_t, uint64_t, uint64_t *);
bool ff_vkdrm_replace(uint64_t, uint64_t *);
bool ff_vkdrm_temp_free(uint64_t);
bool vive_vkdrm_vaapi(uint64_t, uint64_t, uint64_t *);

#endif
