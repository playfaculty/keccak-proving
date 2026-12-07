"""Necessary tight-block profiles at input width 2k-14, using the width-46 companion cuts."""
from collections import Counter

def passes_cut(row, k):
    width = 2*k - 14
    weight = sum(row)
    fee = (weight + len(row)) // 2
    child = k - fee
    residual = width - weight
    if residual <= 0:
        if child > 0:
            return False
    elif (child > residual or 5*child > 3*residual+8 or
          (weight and 2*child > residual+13) or (child <= 33 and 2*child > residual+12)):
        return False

    counts = Counter(row)
    dimension = weight-fee - (width-k)
    for m in range(1, dimension+1):
        nonzero = 2**m - 1
        zeros = {w: 2**max(0,m-(w-1)//2)-1 for w in counts}
        if sum(n*w*zeros[w] for w,n in counts.items()) > nonzero*max(0,-residual-1):
            return False
        for smallest in counts:
            # Select pair-compatible blocks. Keep just one minimum if two cannot coexist.
            total = sum(n*zeros[w] for w,n in counts.items()
                        if w >= smallest and smallest+w >= -residual)
            if 2*smallest < -residual:
                total += zeros[smallest]
            if total > nonzero:
                return False
        eligible = [zeros[w] for w in row if residual+1+w >= 0]
        if sum(eligible)-max(eligible,default=0) > 2**(m-1):
            return False
    return True

def census(k, improved=True):
    previous = {()}
    candidates = []
    while previous:
        following = set()
        for prefix in previous:
            for weight in range(prefix[-1] if prefix else 3, 2*k-68, 2):
                row = prefix + (weight,)
                if row.count(3)>5 or row.count(5)>10 or row.count(3)+row.count(5)>11:
                    continue
                if any(row[:j]+row[j+1:] not in previous for j in range(len(prefix))
                       if row[j]!=row[j+1]):
                    continue
                if not passes_cut(row,k):
                    continue
                following.add(row)
                extra = row.count(27) if improved and row.count(5)<10 else 0
                if not improved:
                    extra = sum(w>21 for w in row)
                marked = 11 + sum((w-1)//2 for w in row) + extra
                small = 6 + sum((w+1)//2 - (w in (3,7)) for w in row)
                if min(marked,small) >= k:
                    candidates.append(row)
        previous = following
    return sorted(candidates)

if __name__ == '__main__':
    lo,hi = census(47),census(48)
    assert lo == []
    assert hi == [ (3,)+(5,)*4+(7,)*8+(9,), (5,)*5+(7,)*9 ]
    assert [len(census(k,False)) for k in (46,47,48)] == [1,3,9]
    print('47:', lo, '48:', hi)
