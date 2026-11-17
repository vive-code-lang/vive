/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "input.h"

#include <errno.h>
#include <stdio.h>
#include <unistd.h>

/* Command selection precedes input ownership. A pipe has one byte of
   pushback for stdio; a descriptor consumer can take that same byte. */
static int pending = EOF;

int ff_cli_peek_stdin(void)
{
    if (pending != EOF) return pending;
    off_t pos = lseek(STDIN_FILENO, 0, SEEK_CUR);
    unsigned char byte;
    ssize_t n;
    do {
        n = pos < 0 ? read(STDIN_FILENO, &byte, 1) : pread(STDIN_FILENO, &byte, 1, pos);
    } while (n < 0 && errno == EINTR);
    if (n != 1) return EOF;
    if (pos < 0) {
        pending = ungetc(byte, stdin);
        return pending;
    }
    return byte;
}

int ff_cli_take_stdin_prefix(void)
{
    if (pending == EOF) return EOF;
    pending = EOF;
    return fgetc(stdin);
}
