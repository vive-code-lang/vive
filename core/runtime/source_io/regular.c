// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static lean_obj_res failure(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

LEAN_EXPORT lean_obj_res vive_read_regular_file(b_lean_obj_arg path, size_t limit, lean_obj_arg world) {
    int fd;
    do { fd = open(lean_string_cstr(path), O_RDONLY | O_CLOEXEC | O_NONBLOCK | O_NOFOLLOW); }
    while (fd < 0 && errno == EINTR);
    if (fd < 0) return failure(strerror(errno));

    struct stat st;
    if (fstat(fd, &st) != 0) {
        int error = errno;
        close(fd);
        return failure(strerror(error));
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return failure("module source must be a regular file");
    }
    // Reading one byte past the observed size also covers files which grow after fstat.
    size_t capacity = (size_t)st.st_size + 1;
    if (limit && capacity > limit) capacity = limit;
    lean_object *data = lean_alloc_sarray(1, capacity, capacity);
    size_t size = 0;
    for (;;) {
        if (size == capacity) {
            if (limit && size == limit) break;
            size_t next = capacity < 4096 ? 4096 : capacity * 2;
            if (limit && next > limit) next = limit;
            lean_object *grown = lean_alloc_sarray(1, next, next);
            memcpy(lean_sarray_cptr(grown), lean_sarray_cptr(data), size);
            lean_dec(data);
            data = grown;
            capacity = next;
        }
        size_t count = capacity - size;
        ssize_t n = read(fd, lean_sarray_cptr(data) + size, count > SSIZE_MAX ? SSIZE_MAX : count);
        if (n == 0) break;
        if (n < 0) {
            if (errno == EINTR) continue;
            int error = errno;
            close(fd);
            lean_dec(data);
            return failure(strerror(error));
        }
        size += (size_t)n;
    }
    close(fd);
    lean_sarray_set_size(data, size);
    return lean_io_result_mk_ok(data);

}
