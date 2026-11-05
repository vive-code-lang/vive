/* Independent link-time audit of the actual FILE/descriptor operations. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unistd.h>

extern FILE *__real_tmpfile(void);
extern int __real_fclose(FILE *);
static FILE *opened;

FILE *__wrap_tmpfile(void) {
    FILE *result = __real_tmpfile();
    if (!result || opened) abort();
    opened = result;
    int fd = fileno(result);
    bool live = fd >= 0 && fcntl(fd, F_GETFD) != -1;
    fprintf(stderr, "{\"audit\":\"open\",\"fd\":%d,\"descriptor_live\":%s}\n",
            fd, live ? "true" : "false");
    return result;
}

int __wrap_fclose(FILE *stream) {
    bool same = stream == opened;
    int fd = fileno(stream);
    struct stat published;
    if (fd < 0 || fstat(STDOUT_FILENO, &published) != 0 || published.st_size < 0)
        abort();
    int result = __real_fclose(stream);
    opened = NULL;
    errno = 0;
    bool closed = fcntl(fd, F_GETFD) == -1 && errno == EBADF;
    fprintf(stderr, "{\"audit\":\"close\",\"fd\":%d,\"same_file\":%s,"
            "\"descriptor_closed\":%s,\"stdout_bytes_before_close\":%" PRIu64 "}\n",
            fd, same ? "true" : "false", closed ? "true" : "false",
            (uint64_t)published.st_size);
    return result;
}
