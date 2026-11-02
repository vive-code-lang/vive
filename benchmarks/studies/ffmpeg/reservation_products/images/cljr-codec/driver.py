"""Rebuild and run the registered CLJR codec and complete file/pipe operations."""
from reservation_products.images.registered_avi.build import build


def jobs(study,products,work):
    from reservation_products.images.registered_avi.receiver import cljr_jobs
    return cljr_jobs(study,products,work)
