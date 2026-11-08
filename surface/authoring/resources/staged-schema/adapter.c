#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <fcntl.h>
#include <unistd.h>

static const char *schema_path;
static const unsigned char *schema_sdl;
static size_t schema_bytes;

void stage_request(const char *path, const unsigned char *sdl, size_t bytes) {
    schema_path = path;
    schema_sdl = sdl;
    schema_bytes = bytes;
}

static FILE *stream(uint64_t handle) { return (FILE *)(uintptr_t)handle; }

static bool unit(int rc, uint64_t *data) {
    *data = 0;
    return rc == 0;
}

bool stage_open(uint64_t *handle, uint64_t *data) {
    *data = 0;
    int fd = open(schema_path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
    if (fd < 0) return false;
    FILE *file = fdopen(fd, "wb");
    if (!file) {
        close(fd);
        return false;
    }
    *handle = (uintptr_t)file;
    return true;
}

bool stage_write(uint64_t handle, uint64_t *data) {
    *data = fwrite(schema_sdl, 1, schema_bytes, stream(handle));
    return true;
}

bool stage_flush(uint64_t handle, uint64_t *data) {
    return unit(fflush(stream(handle)), data);
}

bool stage_sync(uint64_t handle, uint64_t *data) {
    return unit(fsync(fileno(stream(handle))), data);
}

bool stage_close(uint64_t handle, uint64_t *data) {
    return unit(fclose(stream(handle)), data);
}
