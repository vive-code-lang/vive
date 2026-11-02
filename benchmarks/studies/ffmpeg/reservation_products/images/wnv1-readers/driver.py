"""Build and compare the registered WNV1 decoder under its two actual row policies."""
from reservation_products.images.registered_avi.build import build


def jobs(study,products,work):
    from reservation_products.images.registered_avi.receiver import wnv1_jobs
    return wnv1_jobs(study,products,work)
