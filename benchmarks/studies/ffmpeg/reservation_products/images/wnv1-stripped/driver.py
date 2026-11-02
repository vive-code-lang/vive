"""Compare the actual WNV1 whole commands with the same ordinary ELF strip policy."""
from reservation_products.images.registered_avi.build import stripped as build


def jobs(study,products,work):
    from reservation_products.images.registered_avi.receiver import wnv1_jobs
    return wnv1_jobs(study,products,work)
