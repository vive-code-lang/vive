from reservation_products.gif.build import build


def jobs(study, products, work):
    from reservation_products.gif.receiver import jobs_for
    return jobs_for(study, products, work)
