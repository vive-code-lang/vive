/* Checked YUV4MPEG2 exports used by FFmpeg's optional libavformat adapter. */
#ifndef VIVE_Y4M_H
#define VIVE_Y4M_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_y4m_select(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_y4m_size(uint64_t, uint64_t, uint64_t *);
bool vive_y4m_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_y4m_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_y4m_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_y4m_write_frame(uint8_t *, size_t, uint64_t *);
bool vive_y4m_plane(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_y4m_range(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

#endif
