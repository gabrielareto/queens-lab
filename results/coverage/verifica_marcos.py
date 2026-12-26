"""Cobertura máxima con cuatro y cinco reinas independientes.
Comprobación de las bases de una inducción. Python >= 3.10, sin paquetes.
El cálculo se limita a 2 <= k <= 5 y n <= 20. No calcula Q(k,n).

Ejecutar con python3 verifica_marcos.py
La nota README.md justifica la inducción y la poda.
Código de trabajo de ChatGPT para el proyecto n-queens de Gabriel Arellano.
"""
from itertools import product


PATRONES = {
    4: ((-2, -1), (-1, 1), (0, -2), (1, 0)),
    5: ((-2, -1), (-1, 2), (0, 0), (1, -2), (2, 1)),
}


def cubiertas_patron(n, k):
    """Comprobación de la construcción por sus cuatro proyecciones."""
    puntos = PATRONES[k]
    filas = {x for x, y in puntos}
    columnas = {y for x, y in puntos}
    sumas = {x+y for x, y in puntos}
    diferencias = {x-y for x, y in puntos}
    lado = range(-(n//2), n-n//2)
    if not (filas <= set(lado) and columnas <= set(lado)):
        raise ValueError('Patrón fuera del tablero')
    if not all(len(s) == k for s in (filas, columnas, sumas, diferencias)):
        raise ValueError('El patrón tiene ataques')
    return sum(x in filas or y in columnas or x+y in sumas or x-y in diferencias
               for x, y in product(lado, repeat=2))


def testigo_superior(n, k, limite):
    """Busca una colocación que supere el límite. None significa que no existe.
    Cada entero de cobertura tiene un bit por casilla. No se recorren los
    subconjuntos de ese vector. La profundidad de la búsqueda es a lo sumo 5.
    """
    if not (2 <= k <= 5 and k <= n <= 20):
        raise ValueError('Fuera del alcance de este verificador')
    celdas = list(product(range(n), repeat=2))
    sombras = [sum(1 << i for i, (a, b) in enumerate(celdas)
                   if x == a or y == b or abs(x-a) == abs(y-b))
               for x, y in celdas]
    nodos = 0

    def busca(elegidas, union, posibles):
        nonlocal nodos
        nodos += 1
        r = k - len(elegidas)
        falta = limite - union.bit_count()
        # Ganancia inmediata, ordenada de mayor a menor, con desempate por índice.
        orden = sorted((((sombras[p] & ~union).bit_count(), p)
                        for p in posibles), reverse=True)
        for i, (g, p) in enumerate(orden):
            # Si se elige p en primer lugar, ninguna de las r ganancias supera g.
            if len(orden) - i < r or r*g <= falta:
                break
            if r == 1:
                return elegidas + (p,)
            resto = []
            for j in range(i+1, len(orden)):
                h, t = orden[j]
                # Si también se usa t, su contribución es a lo sumo h.
                if (r-1)*g + h <= falta:
                    break
                if not ((sombras[p] >> t) & 1):
                    resto.append(t)
            if len(resto) >= r-1:
                sol = busca(elegidas + (p,), union | sombras[p], resto)
                if sol is not None:
                    return sol
        return None

    sol = busca((), 0, range(n*n))
    if sol is not None:
        sol = tuple(celdas[p] for p in sol)
    return sol, nodos


def verificar():
    print('k   n   cota   nodos')
    casos = [(2, n, 8*n-20) for n in (15, 16)]
    casos += [(3, n, 12*n-43-n%2) for n in (15, 16)]
    casos += [(4, n, 16*n-72) for n in range(11, 17)]
    casos += [(5, n, 20*n-108+n%2) for n in range(13, 21)]
    for k, n, limite in casos:
        if k >= 4 and cubiertas_patron(n, k) != limite:
            raise RuntimeError(('Falla la construcción', n, k))
        sol, nodos = testigo_superior(n, k, limite)
        if sol is not None:
            raise RuntimeError(('Contraejemplo', k, n, limite, sol))
        print(f'{k}  {n:2}  {limite:4}  {nodos:6}', flush=True)
    # Controles adversariales. Aplicar las fórmulas un paso antes debe fallar.
    for k, n, limite in [(4, 10, 88), (5, 12, 132)]:
        sol, _ = testigo_superior(n, k, limite)
        if sol is None:
            raise RuntimeError('No se detectó una cota deliberadamente falsa')
        casillas = list(product(range(n), repeat=2))
        def cubre(p, z):
            x, y = p
            a, b = z
            return x == a or y == b or abs(x-a) == abs(y-b)
        legal = all(not cubre(p, z) for p in sol for z in sol if p != z)
        valor = sum(any(cubre(p, z) for p in sol) for z in casillas)
        if len(set(sol)) != k or not legal or valor <= limite:
            raise RuntimeError('El testigo devuelto no es válido')
        print(f'Control k={k}, n={n}. {valor} > {limite} con {sol}.')
    print('Verificadas las 18 cotas y ambos controles.')


if __name__ == '__main__':
    verificar()
