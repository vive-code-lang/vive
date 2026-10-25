#ifndef COLANG_HOST_ADAPTER_H
#define COLANG_HOST_ADAPTER_H

#include <stddef.h>
#include <stdint.h>

int host_setup_signals(void);
int host_cancelled(void);
void host_cancel(void);
int host_positive(const char *text, size_t *out);
int host_file_size(int fd, size_t *out);
int host_clock(uint64_t *out);
void *host_array(size_t count, size_t width);

#endif
