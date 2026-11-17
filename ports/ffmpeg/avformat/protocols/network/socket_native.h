/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <socket_transfer.h>

bool ff_vive_socket_wait(uint64_t ref, uint64_t writing, uint64_t *status)
{
    ViveSocketIO *io = (ViveSocketIO *)(uintptr_t)ref;
    *status = io->wait == VIVE_SOCKET_TIMEOUT
              ? ff_network_wait_fd_timeout(io->fd, writing, io->h->rw_timeout, &io->h->interrupt_callback)
              : ff_network_wait_fd(io->fd, writing);
    return true;
}

bool ff_vive_socket_transfer(uint64_t ref, uint64_t writing, uint64_t *status)
{
    ViveSocketIO *io = (ViveSocketIO *)(uintptr_t)ref;
    int result = writing ? send(io->fd, io->write_buffer, io->size, MSG_NOSIGNAL)
                         : recv(io->fd, io->read_buffer, io->size, 0);
    *status = result < 0 ? ff_neterrno() : result;
    return true;
}

bool ff_vive_socket_close(uint64_t fd)
{
    closesocket((int)fd);
    return true;
}
